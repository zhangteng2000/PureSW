import SWStart.BetaFlat
import SWStart.PulseColumn

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory
variable {S : Set (H →L[ℂ] H)} {x : H} {a e : H →L[ℂ] H} {r s p q L : ℝ}
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {h : BetaSource d e}
  {k : AzTransfer}

theorem beta_phase_width (r p M : ℝ) (hM : 0 ≤ M) {α : ℝ} (hα : 0 < α) :
    ∃ q : ℝ, 0<q ∧ q≤1 ∧ (∫ t, azEnvelopeErr M q t) ≤ α ∧
      ∀ s, |s-r| ≤ 2*q → ‖azChar p (-s)-azChar p (-r)‖ ≤ α := by
  have hc : Continuous (fun t => azChar p (-t)) := (azCharCont _).comp continuous_neg
  obtain ⟨η,hη,hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=r)) α hα
  have hl := (azEnvelopeErrLim hM).eventually (gt_mem_nhds hα)
  have hu : ∀ᶠ q : ℝ in 𝓝[>] (0:ℝ), q<min 1 (η/2) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨q,hq,hl',hu'⟩ := (Eventually.and (show ∀ᶠ q : ℝ in 𝓝[>] (0:ℝ), 0<q from self_mem_nhdsWithin) (hl.and hu)).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu'
  refine ⟨q,hq,h₁.le,le_of_lt hl',fun s hs => ?_⟩
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hb
  rw [Real.dist_eq]
  linarith

theorem beta_phase_sum {α : ℝ} {c₀ c₁ : ℂ} (hph : ‖c₀-c₁‖ ≤ α) (y z u : H) :
    ‖y-c₁ • z‖^2 ≤ 2*‖y-u‖^2 + 4*‖u-c₀ • z‖^2 + 4*α^2*‖z‖^2 := by
  have hl : ‖y-c₁ • z‖ ≤ ‖y-u‖ + (‖u-c₀ • z‖ + α*‖z‖) := by
    rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
    refine (dist_triangle _ u _).trans (add_le_add le_rfl ((dist_triangle _ (c₀ • z) _).trans ?_))
    rw [dist_eq_norm (c₀ • z),← sub_smul,norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hph (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  nlinarith only [sq_nonneg (‖y-u‖-(‖u-c₀ • z‖+α*‖z‖)),sq_nonneg (‖u-c₀ • z‖-α*‖z‖)]

end PureSW
end
