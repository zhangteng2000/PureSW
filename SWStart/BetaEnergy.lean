import SWStart.FreqPhaseData
import SWStart.SampleResponse
import SWStart.BetaPacket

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

def betaPacket (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (a : H →L[ℂ] H) (k : AzTransfer) (g s : ℝ) :=
  azFilter d.freq_system (azTranslate k s) (d.spin g a)

theorem betaPacket_cont (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (a : H →L[ℂ] H) (k : AzTransfer)
    (g : ℝ) : Continuous (betaPacket d a k g) := azFilterCont _ _ _

theorem betaPacket_bdd (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (a : H →L[ℂ] H) (k : AzTransfer)
    (g : ℝ) : ∃ B : ℝ, ∀ s, ‖betaPacket d a k g s‖ ≤ B := by
  refine ⟨(∫ t, ‖k.w t‖)*‖d.spin g a‖,fun s => ?_⟩
  simpa only [betaPacket,azTranslateWeightNorm] using
    azFilterNorm d.freq_system (azTranslate k s) (d.spin g a)

theorem beta_spin_shift (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (t g : ℝ) (a : H →L[ℂ] H) :
    d.spin t (d.spin g a) = d.spin (t+g) a := by
  unfold StandardModular.spin
  rw [d.m.U_add d.dense_F,star_mul]
  simp only [mul_assoc]

theorem beta_signal (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (k : AzTransfer)
    (a : H →L[ℂ] H) (y : H) (g t : ℝ) :
    azSignal d.freq_system k (d.spin g a) y t = k.w t • d.spin (t+g) a y := by
  rw [← beta_spin_shift]
  simp only [azSignal,StandardModular.spin,d.m.star_U,mul_apply_eq_comp]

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

theorem beta_energy_error (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (a : H →L[ℂ] H)
    (hk : AzWindowRegular k) (g : ℝ) (c : ℂ) :
    Tendsto (fun r => ∫ s, azFejer r s *
      ‖betaPacket d a k g s (a x) - c • a (betaPacket d a k g s x)‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t, ‖k.w t‖^2 * freqBetaError d a c (t+g))) := by
  let U := azResponse d.freq_system k (d.spin g a) (c • a) a 1
  obtain ⟨B,hB⟩ := azResponseBound d.freq_system hk (d.spin g a) (c • a) a 1
  have hl := azEnergyLimit (azResponseInt d.freq_system k (d.spin g a) (c • a) a 1)
    hB (azResponseCont d.freq_system hk (d.spin g a) (c • a) a 1)
  have he (t : ℝ) : ‖U t‖^2 = ‖k.w t‖^2 * freqBetaError d a c (t+g) := by
    dsimp only [U,azResponse]
    rw [one_apply_eq_self,beta_signal,beta_signal,smul_apply,_root_.map_smul,
      smul_comm c (k.w t),← smul_sub,norm_smul,mul_pow]
    rfl
  change Tendsto (fun r => ∫ s, azFejer r s * ‖azHFT U s‖^2)
    _ (𝓝 (∫ t, ‖U t‖^2)) at hl
  simp only [he] at hl
  simp only [U,azResponseFT,one_apply_eq_self,sub_apply,mul_apply_eq_comp,smul_apply] at hl
  exact hl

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

theorem beta_energy_product (h : BetaSource d e) (a : H →L[ℂ] H)
    (hk : AzWindowRegular k) (g v : ℝ) (hr : 0<r) :
    (∫ s, azFejer r s * ‖h.act v a (betaPacket d a k g s x)‖^2) ≤
      ∫ t, ‖k.w t‖^2 * freqBetaProduct h a (t+g) v := by
  let U := azSignal d.freq_system k (d.spin g a) x
  let T := h.act v a
  have hi : Integrable U := azSignalInt d.freq_system k (d.spin g a) x
  obtain ⟨B,hB⟩ := hk.1
  have hf (s : ℝ) : azHFT (fun t => T (U t)) s = T (betaPacket d a k g s x) := by
    have he := T.integral_comp_comm (azHFTInt hi s)
    change (∫ t, T (azChar (-t) s • U t)) = T (azHFT U s) at he
    simp only [_root_.map_smul] at he
    rw [← show azHFT U s = betaPacket d a k g s x from azSignalFT _ _ _ _ _]
    exact he
  have he (t : ℝ) : ‖T (U t)‖^2 = ‖k.w t‖^2 * freqBetaProduct h a (t+g) v := by
    unfold U
    rw [beta_signal,_root_.map_smul,norm_smul,mul_pow]
    rfl
  have hb (t : ℝ) : ‖T (U t)‖ ≤ ‖T‖ * (B*(‖d.spin g a‖*‖x‖)) :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (azSignalBound d.freq_system k _ _ hB t) (norm_nonneg _))
  have hu := azEnergyBound (T.integrable_comp hi) hb hr
  change (∫ s, azFejer r s * ‖azHFT (fun t => T (U t)) s‖^2) ≤
    (∫ t, ‖T (U t)‖^2) at hu
  simp only [hf,he] at hu
  exact hu

end PureSW
end
