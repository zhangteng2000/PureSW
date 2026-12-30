import SWStart.BetaEnergy
import SWStart.BetaPulse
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

theorem BetaSource.time_integrable (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (hk : AzWindowRegular k) (g : ℝ) (hM : 0≤M) (hq : 0<q) (hq' : q≤1) :
    Integrable (fun v => azEnvelopeErr M q v * ∫ t, ‖k.w t‖^2 *
      freqBetaProduct h a (t+g) v) := by
  have hc : Continuous (fun t => d.spin (t+g) a x) := by
    simp only [d.spin_apply]
    exact (d.m.U_cont d.dense_F _).comp (continuous_id.add continuous_const)
  have hb (t : ℝ) : ‖d.spin (t+g) a x‖ ≤ ‖a x‖ := by
    rw [d.spin_apply,unitary_preserves_norm (d.m.unitary _)]
  exact azPulseOuterInt (h.family ha) hM hq hq' hc hb (azWindowVolInt hk)

theorem BetaSource.integrated_product (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (hk : AzWindowRegular k) (g : ℝ) (hM : 0≤M) (hq : 0<q) (hq' : q≤1) (hs : 0<s) :
    (∫ v, azEnvelopeErr M q v * ∫ t, azFejer s t *
        ‖h.act v a (betaPacket d a k g t x)‖^2) ≤
      ∫ v, azEnvelopeErr M q v * ∫ t, ‖k.w t‖^2 * freqBetaProduct h a (t+g) v := by
  refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_)
    (h.time_integrable ha hk g hM hq hq') (ae_of_all _ fun v => ?_)
  · exact mul_nonneg (azEnvelopeErrPos hM hq hq' v) (integral_nonneg (fun t =>
      mul_nonneg (azFejerNonneg hs t) (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_left (beta_energy_product h a hk g v hs)
    (azEnvelopeErrPos hM hq hq' v)

end PureSW
end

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

theorem BetaSource.moving_phase_error (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (hb : h.band p q a) (hk : AzWindowRegular k) (g : ℝ)
    (hM : 0≤M) (hq : 0<q) (hq' : q≤1) (hs : 0<s)
    (hzero : ∀ t, M < |t| → betaPacket d a k g t = 0)
    (hα : (∫ t, azEnvelopeErr M q t) ≤ α) :
    (∫ t, azFejer s t * ‖h.act (-t) a (betaPacket d a k g t x) -
        azChar p (-t) • a (betaPacket d a k g t x)‖^2) ≤
      α * (∫ v, azEnvelopeErr M q v * ∫ t, ‖k.w t‖^2 * freqBetaProduct h a (t+g) v) := by
  let Y := fun t => betaPacket d a k g t x
  have hc : Continuous Y := (betaPacket_cont d a k g).clm_apply continuous_const
  obtain ⟨L,hL⟩ := betaPacket_bdd d a k g
  have hl (t : ℝ) : ‖Y t‖ ≤ L*‖x‖ :=
    ((betaPacket d a k g t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hL t) (norm_nonneg _))
  have hz (t : ℝ) (ht : M < |t|) : Y t=0 := by simp only [Y,hzero _ ht,zero_apply]
  have hi := azPulseErrorIntegral (h.family ha) hM hq hq' (p:=p)
    (fun y => h.shift_eq ha _ (h.packet_fixed ha hb hq) y)
    hc hl hz (azFejerInt s) (azFejerNonneg hs)
  have hh : (h.family ha).T 0=a := h.at_zero ha
  rw [hh] at hi
  have hp := azEnvelopeErrPos hM hq hq'
  refine hi.trans (mul_le_mul hα (h.integrated_product ha hk g hM hq hq' hs)
      (integral_nonneg fun v => ?_) ((integral_nonneg hp).trans hα))
  exact mul_nonneg (hp v) (integral_nonneg fun t =>
    mul_nonneg (azFejerNonneg hs t) (sq_nonneg _))

end PureSW
end
