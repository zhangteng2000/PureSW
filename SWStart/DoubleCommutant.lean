import SWStart.MixedApprox
import SWStart.StepAlgebra

/-! Maximality of the diagonal puts the projection onto the closure of the step vectors in the bicommutant of the step operator algebra. -/
noncomputable section
open Set Filter
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H}
    {π : Rep A H} {D : ℕ → Set (H →L[ℂ] H)}

theorem commute_from_closed_ball (h : MaximalDiagonal π D)
    {T Z : H →L[ℂ] H} (ht : ∀ a, Commute T (π a))
    (hd : ∀ n, ∀ d ∈ D n, Commute T d) (hz : ∀ n, ∀ d ∈ D n, Commute Z d) :
    Commute T Z := by
  let c := ((‖T‖ + 1 : ℝ) : ℂ)
  have hp : 0 < ‖T‖ + 1 := by positivity
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let S := c⁻¹ • T
  have hn : ‖S‖ ≤ 1 := by
    rw [show S = c⁻¹ • T from rfl,norm_smul,norm_inv]
    unfold c
    rw [Complex.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have cs (a : H →L[ℂ] H) (ha : Commute T a) : Commute S a := by
    change c⁻¹ • T * a = a * (c⁻¹ • T)
    rw [smul_mul_assoc,mul_smul_comm,ha.eq]
  have hi := h S hn (fun a => cs _ (ht a)) (fun n d hd' => cs _ (hd n d hd'))
  have he : S * Z = Z * S := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change ⟪S (Z x),y⟫_ℂ = ⟪Z (S x),y⟫_ℂ
    conv => rhs; rw [← ContinuousLinearMap.adjoint_inner_right]
    apply closure_minimal _ (isClosed_eq (continuous_apply (Z x,y))
      (continuous_apply (x,Z.adjoint y))) hi
    rintro _ ⟨n,d,hmem,_,rfl⟩
    change ⟪d (Z x),y⟫_ℂ = ⟪d x,Z.adjoint y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun u => ⟪u,y⟫_ℂ) (DFunLike.congr_fun (hz _ _ hmem).eq.symm x)
  unfold S at he
  rw [smul_mul_assoc,mul_smul_comm] at he
  exact smul_right_injective _ (inv_ne_zero hc) he

/-- We require only that operators commuting with every level and with π(A) lie in the bicommutant of the union of the levels. -/
def Determining (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H)) : Prop :=
  ∀ T Z : H →L[ℂ] H, (∀ a, Commute T (π a)) → (∀ n, ∀ d ∈ D n, Commute T d) →
    (∀ n, ∀ d ∈ D n, Commute Z d) → Commute T Z

theorem determining_of_maximal (h : MaximalDiagonal π D) : Determining π D :=
  fun _ _ => commute_from_closed_ball h

theorem step_double (h : Refining P) (hc : ∀ n i a, Commute (P n i) (π a))
    (hm : Determining π D)
    (hs : ∀ n, D n ⊆ (Submodule.span ℂ (range (P n)) : Set (H →L[ℂ] H)))
    (x : H) : ∃ Z : H →L[ℂ] H, DoubleCommutes (stepAlgebra h hc) Z ∧ star Z x = x ∧
      (∀ y ∈ stepVectors P x, Z y = y) ∧ ∀ v, Z v ∈ (stepVectors P x).topologicalClosure := by
  let M := stepVectors P x
  let K := M.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure M).completeSpace_coe
  have hz (n : ℕ) (i : Fin (m n)) : Commute K.starProjection (P n i) := by
    have hv : MapsTo (P n i) (K : Set H) K :=
      (stepVectors_invariant x h n i).closure (P n i).continuous
    apply ContinuousLinearMap.ext
    intro v
    change K.starProjection (P n i v) = P n i (K.starProjection v)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hv (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    have he := (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal v) _ (hv hy)
    rw [← (h.part n).self i,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left] at he
    exact he
  refine ⟨K.starProjection,?_,?_,fun y hy =>
    Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure hy),
    K.starProjection_apply_mem⟩
  · intro T hT
    refine hm _ _ (fun a => hT _ (piecewise_base hc a)) ?_ ?_
    · intro n d hd
      apply commute_span _ d (hs n hd)
      rintro _ ⟨i,rfl⟩
      exact hT _ (piecewise_projection h π n i)
    · intro n d hd
      apply commute_span _ d (hs n hd)
      rintro _ ⟨i,rfl⟩
      exact hz n i
  · apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    have he := (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal y)
      _ (M.le_topologicalClosure (stepVectors_self P x))
    rw [inner_sub_right] at he
    exact (sub_eq_zero.mp he).symm

theorem step_approx (h : Refining P) (hc : ∀ n i a, Commute (P n i) (π a))
    (hm : Determining π D)
    (hs : ∀ n, D n ⊆ (Submodule.span ℂ (range (P n)) : Set (H →L[ℂ] H)))
    (x v : H) {δ : ℝ} (hd : 0 < δ) :
    ∃ y ∈ stepVectors P x, ∃ T : H →L[ℂ] H, Piecewise P π T ∧
      ‖x - star T x‖^2 + ‖T (v-y)‖^2 ≤ δ := by
  obtain ⟨Z,hz,hx,hy,hv⟩ := step_double h hc hm hs x
  have hp : 0 < δ/4 := by positivity
  obtain ⟨y,hmy,he⟩ := Metric.mem_closure_iff.mp
    (show Z v ∈ closure (stepVectors P x : Set H) from hv v)
      _ (Real.sqrt_pos_of_pos hp)
  have he' := pow_lt_pow_left₀ he (dist_nonneg) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hp.le,dist_eq_norm,← hy y hmy,← map_sub] at he'
  obtain ⟨T,hT,ht⟩ := mixed_approx hz x (v-y) hp
  rw [hx,norm_sub_rev] at ht
  refine ⟨y,hmy,T,hT,?_⟩
  have hn := norm_sub_le (T (v-y)-Z (v-y)) (-Z (v-y))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hn
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2,
    sq_nonneg (‖T (v-y)-Z (v-y)‖ - ‖Z (v-y)‖),sq_nonneg ‖x-star T x‖]

end PureSW
end