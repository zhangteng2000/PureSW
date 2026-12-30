import SWStart.CentralLimit

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

def pinch (p a : H →L[ℂ] H) : H →L[ℂ] H :=
  p*a*p + (1-p)*a*(1-p)

def CutError (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    (p : H →L[ℂ] H) (b : ℝ) : Prop :=
  ∀ a ∈ R, ‖a‖ ≤ 4 → ‖⟪x,a x⟫_ℂ - ⟪x,pinch p a x⟫_ℂ‖ < b

theorem pinch_mem (hp : p ∈ R) {a} (ha : a ∈ R) : pinch p a ∈ R := by
  have h := R.sub_mem R.one_mem hp
  exact R.add_mem (R.mul_mem (R.mul_mem hp ha) hp) (R.mul_mem (R.mul_mem h ha) h)

omit [CompleteSpace H] in
theorem pinch_one (hi : p*p = p) : pinch p 1 = 1 := by
  simp only [pinch,mul_one,sub_mul,mul_sub,one_mul,hi]
  abel

omit [CompleteSpace H] in
theorem pinch_self (hi : p*p = p) (a) : pinch p (p*a) = pinch p (a*p) := by
  have h : (1-p)*p = 0 := by rw [sub_mul,one_mul,hi,sub_self]
  have g : p*(1-p) = 0 := by rw [mul_sub,mul_one,hi,sub_self]
  unfold pinch
  rw [← mul_assoc,hi,← mul_assoc (1-p) p,h,zero_mul,zero_mul,
    mul_assoc (1-p) (a*p),mul_assoc a p (1-p),g,mul_zero,mul_zero,
    mul_assoc p (a*p),mul_assoc a p p,hi,mul_assoc]

omit [CompleteSpace H] in
theorem pinch_left (h : Commute d p) (a) : pinch p (d*a) = d*pinch p a := by
  have g := (Commute.one_right d).sub_right h
  unfold pinch
  rw [← mul_assoc p d,← h.eq,← mul_assoc (1-p) d,← g.eq,mul_add]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem pinch_right (h : Commute d p) (a) : pinch p (a*d) = pinch p a*d := by
  have g := (Commute.one_right d).sub_right h
  unfold pinch
  simp only [add_mul,mul_assoc,h.eq,g.eq]

theorem pinch_vector (hu : SplitPair s t) (hs : s ∈ commutantAlgebra R)
    (ht : t ∈ commutantAlgebra R) (hp : star p = p) (x : H)
    (a) (ha : a ∈ R) :
    ⟪s (p x)+t ((1-p) x),a (s (p x)+t ((1-p) x))⟫_ℂ = ⟪x,pinch p a x⟫_ℂ := by
  have hc {u} (h : u ∈ commutantAlgebra R) (v : H) : a (u v) = u (a v) :=
    DFunLike.congr_fun (commutant_iff.mp h a ha).eq.symm v
  rw [map_add,hc hs,hc ht,ortho_inner hu.left hu.right hu.orth,adj_pair,adj_pair (1-p),
    star_sub,star_one,hp]
  simp only [pinch,add_apply,inner_add_right,mul_apply_eq_comp]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

omit [CompleteSpace H] in
theorem unit_from_coeff {x y : H} (hx : ‖x‖ = 1) (he : ⟪y,y⟫_ℂ = ⟪x,x⟫_ℂ) :
    ‖y‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hx] at he
  have hn : ‖y‖^2 = (1:ℝ)^2 := by exact_mod_cast he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn

theorem commutant_triple (C : StarSubalgebra ℂ (H →L[ℂ] H)) :
    commutantAlgebra (commutantAlgebra (commutantAlgebra C)) = commutantAlgebra C := by
  ext T
  constructor
  · intro ht
    apply commutant_iff.mpr
    intro a ha
    exact commutant_iff.mp ht _ (commutant_iff.mpr fun b hb => (commutant_iff.mp hb a ha).symm)
  · intro ht
    exact commutant_iff.mpr fun b hb => (commutant_iff.mp hb _ ht).symm

theorem pinch_perturb {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hw : Wide (commutantAlgebra (commutantAlgebra C))) (hx : ‖x‖ = 1)
    (hs : star p = p) (hi : p*p = p)
    {r : ℝ} (hr : 0 < r) (he : CutError (commutantAlgebra C) x p (3*r^2/4)) :
    ∃ v, ‖v‖ = 1 ∧ dist x v < 2*r ∧
      ∀ a ∈ commutantAlgebra C, ⟪v,a v⟫_ℂ = ⟪x,pinch p a x⟫_ℂ := by
  let R := commutantAlgebra C
  let D := commutantAlgebra R
  obtain ⟨s,t,hst,hs',ht',_⟩ := id hw
  let y := s 0 (p x) + t 0 ((1-p) x)
  have hy (a) (ha : a ∈ R) : ⟪y,a y⟫_ℂ = ⟪x,pinch p a x⟫_ℂ :=
    pinch_vector (hst 0) (hs' 0) (ht' 0) hs x a ha
  have hn : ‖y‖ = 1 := by
    have h := hy 1 R.one_mem
    rw [pinch_one hi,one_apply_eq_self,one_apply_eq_self] at h
    exact unit_from_coeff hx h
  have hD : IsClosed (D : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  have htest (T) (hT : T ∈ commutantAlgebra D) (ht : ‖T‖ ≤ 2) :
      ‖T x‖^2 - ‖T y‖^2 < 3*r^2/4 := by
    have hT' : T ∈ R := by
      change T ∈ commutantAlgebra (commutantAlgebra (commutantAlgebra C)) at hT
      rwa [commutant_triple] at hT
    have ha := R.mul_mem (show star T ∈ R from star_mem hT') hT'
    have hb : ‖star T*T‖ ≤ 4 := (norm_mul_le _ _).trans (by
      rw [norm_star]
      nlinarith [norm_nonneg T])
    have h := he _ ha hb
    rw [← hy _ ha,mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair,← adj_pair,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    simpa [← Complex.ofReal_pow] using (lt_of_le_of_lt (Complex.re_le_norm _) h)
  obtain ⟨U,hu,hU,hu'⟩ := iso_from_states hD hw hx hn hr htest
  refine ⟨U y,(iso_norm_apply hU _).trans hn,by rwa [dist_comm],?_⟩
  intro a ha
  rw [adj_pair,← mul_apply_eq_comp a,← (commutant_iff.mp hu a ha).eq,
    mul_apply_eq_comp,← mul_apply_eq_comp,hU,one_apply_eq_self,hy a ha]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

theorem joint_perturb {F : Set (H →L[ℂ] H)} (hj : JointCuts R x F) {v : H}
    (hp : p ∈ R) (hs : star p = p) (hi : p*p = p) (hc : ∀ d ∈ F, Commute p d)
    (he : ∀ a ∈ R, ⟪v,a v⟫_ℂ = ⟪x,pinch p a x⟫_ℂ) : JointCuts R v (insert p F) := by
  rintro q (rfl|hq)
  · refine ⟨hp,hs,hi,?_,?_⟩
    · intro a ha
      rw [← mul_apply_eq_comp,← mul_apply_eq_comp a,he _ (R.mul_mem hp ha),
        he _ (R.mul_mem ha hp),pinch_self hi]
    · rintro a (rfl|ha)
      · exact Commute.refl _
      · exact hc _ ha
  · obtain ⟨h,h',h'',hφ,hc'⟩ := hj _ hq
    refine ⟨h,h',h'',?_,?_⟩
    · intro a ha
      rw [← mul_apply_eq_comp,← mul_apply_eq_comp a,he _ (R.mul_mem h ha),
        he _ (R.mul_mem ha h),pinch_left (hc q hq).symm,pinch_right (hc q hq).symm,
        mul_apply_eq_comp,mul_apply_eq_comp]
      exact hφ _ (pinch_mem hp ha)
    · rintro a (rfl|ha)
      · exact (hc _ hq).symm
      · exact hc' _ ha

omit [CompleteSpace H] in
theorem defect_vary {v : H} (hp : ‖p‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    dist (d (p x)) (p (d x)) ≤ dist (d (p v)) (p (d v)) + 2*dist x v := by
  have h := (clm_dist_contract hd (p x) (p v)).trans (clm_dist_contract hp x v)
  have g := (clm_dist_contract hp (d v) (d x)).trans (clm_dist_contract hd v x)
  rw [dist_comm v x] at g
  exact (dist_triangle4 _ (d (p v)) (p (d v)) _).trans (by linarith only [h,g])

def ApproximateCuts (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ x : H, ‖x‖ = 1 → ∀ d ∈ R, star d = d → d*d = d →
    ¬ PreservesVectorState R x d →
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Set (H →L[ℂ] H), F.Finite → JointCuts R x F →
      (∀ p ∈ F, Commute d p) → ∀ b : ℝ, 0 < b →
        ∃ p ∈ R, star p = p ∧ p*p = p ∧ (∀ d ∈ F, Commute p d) ∧
          CutError R x p b ∧ ε ≤ dist (d (p x)) (p (d x))

theorem local_of_approximate {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hw : Wide (commutantAlgebra (commutantAlgebra C)))
    (h : ApproximateCuts (commutantAlgebra C)) : LocalCutProperty (commutantAlgebra C) := by
  intro x hx d hd hs hi hn
  obtain ⟨ε,he,hε⟩ := h x hx d hd hs hi hn
  refine ⟨ε/2,half_pos he,?_⟩
  intro F hf hj hc δ hδ
  let r := min (δ/2) (ε/8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨p,hp,hs',hi',hc',hb,hbig⟩ := hε F hf hj hc (3*r^2/4) (by positivity)
  obtain ⟨v,hv,hxv,hφ⟩ := pinch_perturb hw hx hs' hi' hr hb
  refine ⟨v,p,hv,by linarith only [hxv,show r ≤ δ/2 from min_le_left _ _],
    joint_perturb hj hp hs' hi' hc' hφ,?_⟩
  have h' := hbig.trans (defect_vary (v := v)
    (projection_contracts hs' hi') (projection_contracts hs hi))
  linarith only [h',hxv,show r ≤ ε/8 from min_le_right _ _]

end PureSW
end