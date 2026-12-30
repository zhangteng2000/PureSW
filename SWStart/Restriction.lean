import SWStart.Irreducible
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Equation eq:irreducible-restriction.
Use vector states and complex polarization on unitaries in the commutant, then take their linear span. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem unitary_inner {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (x y : H) :
    ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp,hu.1,one_apply_eq_self]

theorem unitary_preserves_norm {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),unitary_inner hu]

theorem unitary_commutes_on_all (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hi : ScalarCommutant π univ) (B : StarSubalgebra ℂ A)
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ b ∈ B, Commute U (π b)) (a : A) : Commute U (π a) := by
  have hunit (v : H) (hv : ‖v‖ = 1) : vectorFunctional π (U v) = vectorFunctional π v := by
    apply hsep (pure_vector_of_scalar π hi ((unitary_preserves_norm hu v).trans hv))
      (pure_vector_of_scalar π hi hv)
    intro b hb
    change ⟪U v,π b (U v)⟫_ℂ = ⟪v,π b v⟫_ℂ
    have he : π b (U v) = U (π b v) := DFunLike.congr_fun (hc b hb).eq.symm v
    rw [he,unitary_inner hu]
  have hdiag (v : H) : ⟪U v,π a (U v)⟫_ℂ = ⟪v,π a v⟫_ℂ := by
    by_cases hz : v = 0
    · simp [hz]
    let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have he : ⟪U w,π a (U w)⟫_ℂ = ⟪w,π a w⟫_ℂ := DFunLike.congr_fun (hunit w hw) a
    have he' : v = (‖v‖ : ℂ) • w := by
      rw [Complex.coe_smul]
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) v).symm
    rw [he',map_smul U (‖v‖ : ℂ) w,map_smul (π a) (‖v‖ : ℂ) (U w),
      map_smul (π a) (‖v‖ : ℂ) w,inner_smul_left,inner_smul_left,inner_smul_right,
      inner_smul_right,he]
  have hconj : star U * π a * U = π a := by
    have hh : (star U * π a * U).toLinearMap = (π a).toLinearMap := by
      apply (ext_inner_map _ _).mp
      intro v
      apply (star_injective : Function.Injective (star : ℂ → ℂ))
      change star ⟪(star U * π a * U) v,v⟫_ℂ = star ⟪π a v,v⟫_ℂ
      rw [Complex.star_def,inner_conj_symm,inner_conj_symm,
        mul_apply_eq_comp,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right,hdiag]
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hh x
  show U * π a = π a * U
  have hh := congrArg (fun T : H →L[ℂ] H => U * T) hconj
  rw [← mul_assoc,← mul_assoc,hu.2,one_mul] at hh
  exact hh.symm

theorem commute_of_commute_unitaries {R : Type*} [CStarAlgebra R] (C : StarSubalgebra ℂ R)
    [IsClosed (C : Set R)] (a : R)
    (h : ∀ U : unitary C, Commute U.val.val a) (z : C) : Commute (z : R) a := by
  have hz : z ∈ Submodule.span ℂ (unitary C : Set C) := by
    rw [CStarAlgebra.span_unitary]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz => exact h ⟨z,hz⟩
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul c x _ hx =>
    show (c • (x : R)) * a = a * (c • (x : R))
    rw [smul_mul_assoc,mul_smul_comm,hx.eq]

/-- In §2, restriction to a unital subalgebra separating pure states preserves irreducibility. -/
theorem irreducible_restriction (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (B : StarSubalgebra ℂ A) (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hi : ScalarCommutant π univ) : ScalarCommutant π (B : Set A) := by
  intro T ht
  let C := StarSubalgebra.centralizer ℂ (π '' (B : Set A))
  let _ : IsClosed (C : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  have hTC : T ∈ C := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨(ht b hb).eq.symm,by rw [← map_star]; exact (ht _ (star_mem hb)).eq.symm⟩
  apply hi
  intro a _
  refine commute_of_commute_unitaries C (π a) ?_ ⟨T,hTC⟩
  intro U
  apply unitary_commutes_on_all π hi B hsep (unitary_in_ambient U)
  intro b hb
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp U.val.property _ ⟨b,hb,rfl⟩).1.symm

end PureSW
end