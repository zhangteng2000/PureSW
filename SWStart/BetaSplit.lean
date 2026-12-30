import SWStart.BetaIntegral
import SWStart.BetaWidth
import SWStart.BetaSample
import SWStart.PulseIntegral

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

variable {α ε M δ : ℝ} {c : ℂ}

theorem BetaSource.energy_split (h : BetaSource d e) (ha : a ∈ (freqB S x))
    {Y : ℝ → H →L[ℂ] H} (hy : Continuous Y) {B : ℝ} (hB : ∀ s, ‖Y s‖ ≤ B)
    (hp : ∀ s, ‖azChar p (-s)-c‖ ≤ α ∨ Y s = 0) (hr : 0<r) :
    (∫ s, azFejer r s * ‖Y s (a x) - c • a (Y s x)‖^2) ≤
      2 * (∫ s, azFejer r s * ‖(Y s*a - h.act (-s) a*Y s) x‖^2) +
      4 * (∫ s, azFejer r s *
        ‖h.act (-s) a (Y s x) - azChar p (-s) • a (Y s x)‖^2) +
      4 * α^2 * (∫ s, azFejer r s * ‖a (Y s x)‖^2) := by
  have hc : Continuous (fun s => Y s x) := hy.clm_apply continuous_const
  have hb (s : ℝ) : ‖Y s x‖ ≤ B*‖x‖ :=
    ((Y s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB s) (norm_nonneg _))
  have hi := azPulseInnerInt (h.family ha) p hc hb (azFejerInt r)
  change Integrable (fun s => azFejer r s *
      ‖h.act (-s) a (Y s x) - azChar p (-s) • h.act 0 a (Y s x)‖^2) at hi
  rw [h.at_zero ha] at hi
  obtain ⟨L,hL⟩ := h.rad_response_bound ha hB
  have h₁ := beta_sq_int (azFejerInt r) (h.rad_response_cont ha hy) hL
  have h₃ := beta_sq_int (azFejerInt r) (a.continuous.comp hc) (B := ‖a‖*(B*‖x‖))
    (fun s => (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _)))
  apply beta_integral_bound h₁ hi h₃ (fun s => mul_nonneg (azFejerNonneg hr s) (sq_nonneg _))
  intro s
  dsimp only [Function.comp_apply]
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  rcases hp s with hl|hl
  · have hh := mul_le_mul_of_nonneg_left
      (beta_phase_sum hl (Y s (a x)) (a (Y s x)) (h.act (-s) a (Y s x))) (azFejerNonneg hr s)
    linarith only [hh]
  simp [hl]

end PureSW
end
