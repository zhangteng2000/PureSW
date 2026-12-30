import SWStart.CutSeparation

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y p q : H →L[ℂ] H} {s t : ℝ} {x y : H}
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {z : H} {k ε : ℝ}

theorem cut_error_of_match (hx : ‖x‖ = 1)
    (hp : p ∈ R) (hs : star p = p) (hi : p*p = p)
    (hq : q ∈ commutantAlgebra R) (hq' : star q = q)
    {b : ℝ} (h : dist (p x) (q x) < b/16) : CutError R x p b := by
  intro a ha hn
  let g := p*a - a*p
  have hg : g ∈ R := R.sub_mem (R.mul_mem hp ha) (R.mul_mem ha hp)
  have hu := projection_contracts hs hi
  have he : ‖g‖ ≤ 8 := by
    apply (norm_sub_le _ _).trans
    have h₁ := (norm_mul_le p a).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
    have h₂ := (norm_mul_le a p).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    linarith only [h₁,h₂,hn]
  have hid : a-pinch p a = p*g-g*p := by
    have hp' : a*p*p = a*p := by rw [mul_assoc,hi]
    unfold g pinch
    rw [mul_sub p (p*a),← mul_assoc p p,hi,sub_mul (p*a),hp']
    simp only [sub_mul,mul_sub,mul_one,one_mul,mul_assoc]
    abel
  rw [← inner_sub_right,← sub_apply,hid,sub_apply,inner_sub_right]
  apply (pair_cut_error hx hs hq hq' hg).trans_lt
  rw [dist_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith only [he] : 2*‖g‖ ≤ 16)
    dist_nonneg).trans_lt (by linarith only [h])

theorem cut_move_of_match {d : H →L[ℂ] H} (hd : d ∈ R) (hn : ‖d‖ ≤ 1)
    (hq : q ∈ commutantAlgebra R)
    (he : dist (p x) (q x) < ε/2) (hz : ε < dist (p (d x)) (q (d x))) :
    ε/2 ≤ dist (d (p x)) (p (d x)) := by
  have hh := (clm_dist_contract hn (p x) (q x)).trans_lt he
  rw [← mul_apply_eq_comp d q,← (commutant_iff.mp hq _ hd).eq,mul_apply_eq_comp] at hh
  linarith only [hh,hz,dist_triangle (p (d x)) (d (p x)) (q (d x)),
    dist_comm (d (p x)) (p (d x))]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive lower bound on the magnitude of a commutator expectation gives a uniform lower bound on projection displacement. -/
theorem detect_of_balanced
    (h : ∀ S : Set (H →L[ℂ] H), BalancedPairs (StarSubalgebra.centralizer ℂ S)) :
    DetectCuts H := by
  intro L c hc
  let ε := c/(64*(|L|+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hce : ε*(64*(|L|+1)) = c := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε/2,half_pos hε,?_⟩
  intro S x hx d hd hs hi a ha hn hsig b hb
  have hg : 2*‖a‖*(16*ε) < CutSignal x d a := by
    have h' := mul_le_mul_of_nonneg_right (hn.trans (le_abs_self L)) hε.le
    linarith only [h',hce,hε,hc,hsig]
  have hp : PairDisplacement (StarSubalgebra.centralizer ℂ S) x (d x) (8*ε) := by
    intro t ht
    have hh := pair_gap (h S) hx hd hs (projection_contracts hs hi) ha (by positivity) hg ht
    rw [show 8*ε = 16*ε/2 by ring]
    exact selfadj_pair hh
  obtain ⟨p,hp₁,hp₂,hp₃,q,hq,hq',_,hpx,hpd⟩ := proj_of_pair hx hε hp _
    (lt_min (show 0 < b/16 by positivity) (half_pos hε))
  exact ⟨p,hp₁,hp₂,hp₃,cut_error_of_match hx hp₁ hp₂ hp₃ hq hq' (lt_min_iff.mp hpx).1,
    cut_move_of_match hd (projection_contracts hs hi) hq (lt_min_iff.mp hpx).2 hpd⟩

universe u

def PairSymmetry : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (S : Set (K →L[ℂ] K)),
    BalancedPairs (StarSubalgebra.centralizer ℂ S)

theorem uniform_detection_of_pairs (h : PairSymmetry.{u}) : UniformCutDetection.{u} := by
  intro K _ _ _ _
  exact detect_of_balanced (h K)

theorem no_trace_of_pairs (h : PairSymmetry.{u}) : NoTraceStep.{u} :=
  no_trace_of_detect (uniform_detection_of_pairs h)

theorem core_of_pairs (h : PairSymmetry.{u}) : SeparableCase.{u} :=
  core_after_large (no_trace_of_pairs h)

theorem main_of_pairs (h : PairSymmetry.{u}) : MainStatement.{u} :=
  main_after_large (no_trace_of_pairs h)

end PureSW
end