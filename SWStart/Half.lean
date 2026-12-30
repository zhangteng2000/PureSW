import SWStart.Strict
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Use the support projection of the positive part to halve the approximation error for a self-adjoint operator. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {R : Type*} [CStarAlgebra R]

theorem half_radius (S : R) (hs : IsSelfAdjoint S)
    (hp : ∀ t ∈ spectrum ℝ S, 0 ≤ t) :
    ‖S - (‖S‖/2) • (1:R)‖ ≤ ‖S‖/2 := by
  nontriviality R
  let r := ‖S‖/2
  let X := S - algebraMap ℝ R r
  have hx : IsSelfAdjoint X := by
    unfold X
    rw [Algebra.algebraMap_eq_smul_one]
    unfold IsSelfAdjoint
    rw [star_sub,hs.star_eq,star_smul,star_trivial,star_one]
  have bound (z : ℝ) (hz : z ∈ spectrum ℝ X) : -r ≤ z ∧ z ≤ r := by
    have he : z+r ∈ spectrum ℝ S := by
      have ht := (spectrum.add_mem_add_iff (s := r)).mpr hz
      rwa [show algebraMap ℝ R r + X = S by unfold X; abel] at ht
    have h1 := hp _ he
    have h2 := spectrum.norm_le_norm_of_mem he
    rw [Real.norm_of_nonneg h1] at h2
    unfold r at *
    constructor <;> linarith
  rw [← Algebra.algebraMap_eq_smul_one]
  change ‖X‖ ≤ r
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum X hx with h|h
  · exact (bound _ h).2
  · exact neg_le_neg_iff.mp (bound _ h).1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem support_for_sign (S : H →L[ℂ] H) :
    ∃ p : H →L[ℂ] H, star p = p ∧ p*p = p ∧ p*S⁺ = S⁺ ∧ p*S⁻ = 0 ∧
      ∀ T : H →L[ℂ] H, Commute S T → Commute S (star T) → Commute p T := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let M := LinearMap.range (S⁺).toLinearMap
  let K := M.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure M).completeSpace_coe
  have he : IsStarProjection K.starProjection := isStarProjection_starProjection
  refine ⟨K.starProjection,he.2.star_eq,he.1,?_,?_,?_⟩
  · exact ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure ⟨x,rfl⟩)
  · apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (S⁻ x) = 0
    apply Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem
    rw [sub_zero]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    apply closure_minimal (s := (M : Set H)) _
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hy
    rintro _ ⟨z,rfl⟩
    change ⟪S⁺ z,S⁻ x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      (CFC.posPart_nonneg S).isSelfAdjoint.star_eq,← mul_apply_eq_comp,CFC.posPart_mul_negPart]
    simp
  · have inv (T : H →L[ℂ] H) (ht : Commute S T) : MapsTo T (K : Set H) K := by
      have hm : MapsTo T (M : Set H) M := by
        rintro _ ⟨x,rfl⟩
        exact ⟨T x,DFunLike.congr_fun (ht.cfcₙ_real (·⁺ : ℝ → ℝ)).eq x⟩
      exact hm.closure T.continuous
    intro T ht hs
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (T x) = T (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv T ht (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal x) _ (inv _ hs hy)

theorem halve_selfadjoint {S : H →L[ℂ] H} (hs : IsSelfAdjoint S) :
    ∃ p : H →L[ℂ] H, star p = p ∧ p*p = p ∧
      (∀ T : H →L[ℂ] H, Commute S T → Commute S (star T) → Commute p T) ∧
      ‖S - (‖S‖/2) • (p+p-1)‖ ≤ ‖S‖/2 := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨p,hp,hi,hpos,hneg,hc⟩ := support_for_sign S
  let U := p+p-1
  have ha : star U = U := by simp only [U,star_sub,star_add,star_one,hp]
  have hu : U*U = 1 := by
    simp only [U,sub_mul,add_mul,mul_sub,mul_add,mul_one,one_mul,hi]
    abel
  have hU : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [ha,hu],by rw [ha,hu]⟩
  have he : U * S = S⁺ + S⁻ := by
    calc
      U*S = U * (S⁺ - S⁻) := by rw [CFC.posPart_sub_negPart S hs]
      _ = S⁺ + S⁻ := by
        simp only [U,sub_mul,add_mul,mul_sub,one_mul,hpos,hneg]
        abel
  have hps : 0 ≤ U*S := he.symm ▸ add_nonneg (CFC.posPart_nonneg S) (CFC.negPart_nonneg S)
  refine ⟨p,hp,hi,hc,?_⟩
  have hh := half_radius (U*S) hps.isSelfAdjoint
    (fun _ ht => spectrum_nonneg_of_nonneg hps ht)
  rw [CStarRing.norm_mem_unitary_mul S hU] at hh
  change ‖S - (‖S‖/2) • U‖ ≤ _
  rw [← CStarRing.norm_mem_unitary_mul _ hU,mul_sub,mul_smul_comm,hu]
  exact hh

end PureSW
end