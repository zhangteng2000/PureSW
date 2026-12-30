import SWStart.States
import Mathlib.Analysis.CStarAlgebra.Unitization

/-! Use an increasing approximate identity to extend a state to the external unitization. -/
noncomputable section
open Set Filter
open scoped ComplexOrder Topology
namespace PureSW
universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
local notation "U" => Unitization ℂ A

def liftFunctional (φ : A →L[ℂ] ℂ) : U →L[ℂ] ℂ where
  toFun := fun x => x.fst + φ x.snd
  map_add' := by
    intro a b
    rw [Unitization.fst_add, Unitization.snd_add, map_add, add_add_add_comm]
  map_smul' := by
    intro c a
    simp only [Unitization.fst_smul, Unitization.snd_smul, map_smul, RingHom.id_apply, smul_add]
  cont := Unitization.continuous_fst.add (φ.continuous.comp Unitization.continuous_snd)

@[simp] theorem liftFunctional_one (φ : A →L[ℂ] ℂ) : liftFunctional φ 1 = 1 := by
  change (1 : ℂ) + φ 0 = 1
  rw [map_zero, add_zero]

@[simp] theorem liftFunctional_inr (φ : A →L[ℂ] ℂ) (x : A) : liftFunctional φ (x : U) = φ x := by
  change 0 + φ x = φ x
  rw [zero_add]

theorem lift_zero_state : liftFunctional (0 : A →L[ℂ] ℂ) ∈ states U := by
  apply state_of_contracting_unital _ (liftFunctional_one _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x.fst + (0 : ℂ)‖ ≤ 1 * ‖x‖
  rw [add_zero, one_mul, Unitization.norm_eq_sup]
  exact le_max_left _ _

/-- If φ is a state, then x ↦ x.fst + φ x.snd is a state on the unitization. -/
theorem lift_state {φ : A →L[ℂ] ℂ} (hφ : φ ∈ states A) : liftFunctional φ ∈ states U := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone φ := by
    apply (monotone_iff_map_nonneg φ).2
    intro a ha
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hφ.2 b
  have hu := CStarAlgebra.increasingApproximateUnit A
  let _ : (CStarAlgebra.approximateUnit A).NeBot := hu.neBot
  have hlim := (ContinuousLinearMap.monotone_iff_tendsto_nhds_opNorm hu).mp hm
  rw [hφ.1, Complex.ofReal_one] at hlim
  apply state_of_contracting_unital _ (liftFunctional_one _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have ht : Tendsto (fun e : A => x.fst * φ e + φ (x.snd * e))
      (CStarAlgebra.approximateUnit A) (𝓝 (x.fst * 1 + φ x.snd)) :=
    (tendsto_const_nhds.mul hlim).add
      ((φ.continuous.tendsto x.snd).comp (hu.tendsto_mul_left x.snd))
  rw [mul_one] at ht
  change ‖x.fst + φ x.snd‖ ≤ ‖x‖
  apply le_of_tendsto ht.norm
  filter_upwards [hu.eventually_norm] with e he
  have hp : ((x.fst • e + x.snd * e : A) : U) = x * (e : U) := by
    rw [Unitization.inr_add, ← Unitization.inl_mul_inr, Unitization.inr_mul, ← add_mul,
      Unitization.inl_fst_add_inr_snd_eq]
  calc
    ‖x.fst * φ e + φ (x.snd * e)‖ = ‖φ (x.fst • e + x.snd * e)‖ := by
      rw [map_add, map_smul, smul_eq_mul]
    _ ≤ ‖φ‖ * ‖x.fst • e + x.snd * e‖ := φ.le_opNorm _
    _ = ‖x * (e : U)‖ := by
      rw [hφ.1, one_mul, ← hp, Unitization.norm_inr]
    _ ≤ ‖x‖ * ‖(e : U)‖ := norm_mul_le _ _
    _ ≤ ‖x‖ := by
      rw [Unitization.norm_inr]
      exact mul_le_of_le_one_right (norm_nonneg _) he

end PureSW
end