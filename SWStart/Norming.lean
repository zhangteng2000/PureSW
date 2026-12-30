import SWStart.Pairs
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Lift purity from C to A using a dense family of right actions. -/
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology ComplexOrder
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

theorem state_cs {F : A →L[ℂ] ℂ} (hf : F ∈ states A) (x y : A) :
    ‖F (star x * y)‖ ≤ Real.sqrt ‖F (star x * x)‖ * ‖y‖ ∧
    F (star x) = star (F x) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone F := by
    apply (monotone_iff_map_nonneg F).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hf.2 b
  let t : A →ₚ[ℂ] ℂ := ⟨F.toLinearMap,hm⟩
  refine ⟨(PositiveLinearMap.norm_map_star_mul_le t x y).trans ?_,map_star t x⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,(F.le_opNorm _).trans ?_⟩
  rw [hf.1,one_mul,CStarRing.norm_star_mul_self,sq]

theorem eval_square_le {F : A →L[ℂ] ℂ} (hf : F ∈ states A) (x : A) :
    ‖F x‖ ^ 2 ≤ (F (star x * x)).re := by
  have h := (state_cs hf x 1).1
  have h10 : (1 : A) ≠ 0 := fun he => zero_ne_one
    ((map_zero F).symm.trans ((congrArg F he.symm).trans (state_apply_one hf)))
  let _ : Nontrivial A := ⟨1,0,h10⟩
  have hn : ‖(1 : A)‖ ≤ 1 := norm_one.le
  rw [mul_one,(state_cs hf x 1).2,norm_star] at h
  have hb := h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hn)
  have ht := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt (norm_nonneg _)] at ht
  have he : (F (star x * x)).re = ‖F (star x * x)‖ := by
    exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hf.2 x))
  rw [he]
  exact ht

theorem annihilator_quotient_bound (B : StarSubalgebra ℂ A)
    {F G : A →L[ℂ] ℂ} (hf : F ∈ states A) (hg : G ∈ states A)
    (he : ∀ b ∈ B, F b = G b) (x : A) :
    ‖F x - G x‖ ≤ 2 * ‖(subspace B).mkQ x‖ := by
  rw [quotient_norm_eq_infDist]
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨b,hb,hd⟩ := (infDist_lt_iff (show (subspace B : Set A).Nonempty from
    ⟨0,B.zero_mem⟩)).mp (lt_add_of_pos_right (infDist x (subspace B : Set A)) (half_pos hε))
  have hh : F x - G x = F (x-b) - G (x-b) := by
    rw [map_sub,map_sub,he b hb,sub_sub_sub_cancel_right]
  rw [hh]
  apply (norm_sub_le _ _).trans_lt
  have h1 := F.le_opNorm (x-b)
  have h2 := G.le_opNorm (x-b)
  rw [hf.1,one_mul] at h1
  rw [hg.1,one_mul] at h2
  rw [dist_eq_norm] at hd
  linarith

theorem unitary_square_control {F : A →L[ℂ] ℂ} (hf : F ∈ states A)
    {u r : A} (hu : u ∈ unitary A) (hr : r ∈ unitary A) :
    (F (star (r-u) * (r-u))).re ≤ 2 * ‖F (star u * (r-u))‖ := by
  have hs : star (r-u)*(r-u) = -(star (star u*(r-u))) - star u*(r-u) := by
    rw [star_sub,sub_mul,mul_sub,hr.1,star_mul,star_star,star_sub,sub_mul,hu.1,neg_sub]
  rw [hs,map_sub,map_neg,(state_cs hf (star u*(r-u)) 1).2,Complex.sub_re,Complex.neg_re,
    Complex.star_def,Complex.conj_re]
  linarith [neg_le_abs (F (star u * (r-u))).re, Complex.abs_re_le_norm (F (star u * (r-u)))]

theorem approximate_by_difference {F G : A →L[ℂ] ℂ}
    (hf : F ∈ states A) (hg : G ∈ states A) (c y : A) :
    ‖F y‖ ≤ ‖F (star c * y) - G (star c * y)‖ +
      (Real.sqrt ‖F (star (1-c) * (1-c))‖ + Real.sqrt ‖G (star c * c)‖) * ‖y‖ := by
  have hh : F y = F (star (1-c)*y) + (F (star c*y) - G (star c*y) + G (star c*y)) := by
    rw [sub_add_cancel,← map_add,← add_mul,← star_add,sub_add_cancel,star_one,one_mul]
  have hn := norm_add_le (F (star (1-c)*y)) (F (star c*y)-G (star c*y) + G (star c*y))
  rw [← hh] at hn
  linarith [(state_cs hf (1-c) y).1,(state_cs hg c y).1,
    norm_add_le (F (star c*y)-G (star c*y)) (G (star c*y))]


def Selects (F G : A →L[ℂ] ℂ) (C : StarSubalgebra ℂ A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c ∈ C, Real.sqrt ‖F (star (1-c) * (1-c))‖ < ε ∧
    Real.sqrt ‖G (star c * c)‖ < ε

theorem unitary_in_ambient {B : StarSubalgebra ℂ A} (u : unitary B) :
    u.val.val ∈ unitary A :=
  ⟨congrArg (fun t : B => (t : A)) u.property.1,
   congrArg (fun t : B => (t : A)) u.property.2⟩

/-- Approximate each unitary of B by unitaries in C in the mean-square seminorm of F. -/
theorem unitary_approx (B C : StarSubalgebra ℂ A) {D : Set (unitary B)}
    (hd : DenseRightFamily B D) (hinc : ∀ r ∈ D, r.val.val ∈ C)
    {F G : A →L[ℂ] ℂ} (hf : F ∈ states A) (hg : G ∈ states A)
    (he : ∀ b ∈ B, F b = G b) (hs : Selects F G C)
    (u : unitary B) (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ C, (F (star (r-u.val.val) * (r-u.val.val))).re < ε := by
  have h10 : (1 : A) ≠ 0 := fun he' => zero_ne_one
    ((map_zero F).symm.trans ((congrArg F he'.symm).trans (state_apply_one hf)))
  let _ : Nontrivial A := ⟨1,0,h10⟩
  have h16 : 0 < ε/16 := by linarith
  obtain ⟨c,_,hc,hg'⟩ := hs _ h16
  obtain ⟨r,hr,ht⟩ := hd u
  let x := star c * star u.val.val
  obtain ⟨n,hn⟩ := ((ht x).eventually (gt_mem_nhds h16)).exists
  let v := (r n).val.val
  let y := star u.val.val * (v - u.val.val)
  have hu := unitary_in_ambient u
  have hv := unitary_in_ambient (r n)
  have hy : ‖y‖ ≤ 2 := by
    apply (norm_mul_le _ _).trans
    rw [norm_star,CStarRing.norm_of_mem_unitary hu,one_mul]
    apply (norm_sub_le _ _).trans
    rw [CStarRing.norm_of_mem_unitary hv,CStarRing.norm_of_mem_unitary hu,one_add_one_eq_two]
  have hx : ‖(subspace B).mkQ (star c * y)‖ < ε/16 := by
    dsimp only [y]
    rw [← mul_assoc,mul_sub]
    exact hn
  have hq := annihilator_quotient_bound B hf hg he (star c * y)
  have ha := approximate_by_difference hf hg c y
  have hy' := mul_le_mul_of_nonneg_left hy (add_nonneg
    (Real.sqrt_nonneg ‖F (star (1-c)*(1-c))‖) (Real.sqrt_nonneg ‖G (star c * c)‖))
  refine ⟨v,hinc _ (hr n),(unitary_square_control hf hu hv).trans_lt ?_⟩
  change 2 * ‖F y‖ < ε
  linarith

/-- A convex decomposition is trivial on C, then on B by mean-square approximation, and finally on A. -/
theorem pure_of_right_family (B C : StarSubalgebra ℂ A) [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    {D : Set (unitary B)} (hd : DenseRightFamily B D) (hinc : ∀ r ∈ D, r.val.val ∈ C)
    (hcover : ∀ a : A, ∃ c : C, a - (c : A) ∈ B)
    {F G : A →L[ℂ] ℂ} (hf : F ∈ states A) (hg : G ∈ states A)
    (hf' : restrictState C F ∈ pureStates C)
    (he : ∀ b ∈ B, F b = G b) (hs : Selects F G C) : F ∈ pureStates A := by
  refine ⟨hf,?_⟩
  rintro M hM N hN ⟨a,b,ha,hb,hab,hcomb⟩
  have hc : restrictState C M = restrictState C F := by
    apply hf'.2 (restrict_mem_states C hM) (restrict_mem_states C hN)
    refine ⟨a,b,ha,hb,hab,?_⟩
    exact ContinuousLinearMap.ext fun z => DFunLike.congr_fun hcomb (z : A)
  have hMC (x : A) (hx : x ∈ C) : M x = F x := DFunLike.congr_fun hc ⟨x,hx⟩
  have hu (u : unitary B) : M u.val.val = F u.val.val := by
    by_contra hn
    let t := M u.val.val - F u.val.val
    have ht : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _
    let ε := a * ‖t‖ ^ 2 / (2*(1+a))
    have hε : 0 < ε := div_pos (mul_pos ha ht) (mul_pos two_pos (add_pos one_pos ha))
    obtain ⟨r,hr,hr'⟩ := unitary_approx B C hd hinc hf hg he hs u ε hε
    let w := r-u.val.val
    have hD : a * (M (star w*w)).re ≤ (F (star w*w)).re := by
      have h := DFunLike.congr_fun hcomb (star w*w)
      change a • M (star w*w) + b • N (star w*w) = F (star w*w) at h
      rw [← h,Complex.add_re,Complex.smul_re,Complex.smul_re]
      exact le_add_of_nonneg_right (mul_nonneg hb.le (Complex.nonneg_iff.mp (hN.2 _)).1)
    have heq : t = F w - M w := by
      dsimp [w,t]
      rw [map_sub,map_sub,hMC r hr,sub_sub_sub_cancel_left]
    have h1 := norm_sub_le (F w) (M w)
    rw [← heq] at h1
    have h2 : ‖t‖^2 ≤ 2 * (‖F w‖^2 + ‖M w‖^2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,sq_nonneg (‖F w‖ - ‖M w‖)]
    have h3 := (mul_le_mul_of_nonneg_left (eval_square_le hM w) ha.le).trans hD
    have h4 := mul_le_mul_of_nonneg_left (eval_square_le hf w) ha.le
    have h5 := mul_le_mul_of_nonneg_left h2 ha.le
    have h6 : (F (star w*w)).re * (2*(1+a)) < a * ‖t‖ ^ 2 :=
      (lt_div_iff₀ (mul_pos two_pos (add_pos one_pos ha))).mp hr'
    linarith
  have hMB (x : B) : M (x : A) = F (x : A) := by
    have hm : x ∈ Submodule.span ℂ (unitary B : Set B) := by
      rw [CStarAlgebra.span_unitary]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem z hz => exact hu ⟨z,hz⟩
    | zero => change M 0 = F 0; rw [map_zero,map_zero]
    | add x y _ _ hx hy =>
      change M ((x : A) + (y : A)) = F ((x : A) + (y : A))
      rw [map_add,map_add,hx,hy]
    | smul z x _ hx =>
      change M (z • (x : A)) = F (z • (x : A))
      rw [map_smul,map_smul,hx]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨c,hc'⟩ := hcover x
  have he' : M (x - (c:A)) = F (x - (c:A)) := hMB ⟨_,hc'⟩
  rw [map_sub,map_sub,hMC c c.property] at he'
  exact sub_left_inj.mp he'

end PureSW
end