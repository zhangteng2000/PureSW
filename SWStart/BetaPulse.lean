import SWStart.BetaGram
import SWStart.PulseColumn
import SWStart.BetaPacket
import SWStart.BetaSample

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

theorem beta_weight_sq {w : ℝ} (hw : 0≤w) (y : H) :
    ‖(Real.sqrt w:ℂ) • y‖^2 = w * ‖y‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hw]

theorem BetaSource.packet_fixed (h : BetaSource d e)
    (ha : a ∈ (freqB S x)) (hb : h.band p q a) (hq : 0<q) :
    h.filter (azFlat p q (2*q) hq.le (by linarith)) ha = a :=
  h.filter_fix _ ha hb.2.1 (azFlatOne _ hq.le (by linarith))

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

theorem BetaSource.packet_column (h : BetaSource d e)
    {ι : Type*} [Fintype ι] {Y : ι → H →L[ℂ] H} (hY : ∀ i, Y i ∈ (freqB S x))
    (hb : ∀ i, h.band p q (Y i)) (hq : 0 < q) (hq' : q ≤ 1)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, |s i| ≤ M) (hL : 0 ≤ L)
    (hl : ∀ z, (∑ i, w i * ‖Y i z‖^2) ≤ L * ‖z‖^2)
    (z : H) : (∑ i, w i * ‖h.act (s i) (Y i) z‖^2) ≤
      (azEnvelopeMass M)^2 * (L * ‖z‖^2) := by
  let v := fun i t => (Real.sqrt (w i):ℂ) • h.act t (Y i) z
  have hv (t : ℝ) : (∑ i, ‖v i t‖^2) ≤ L * ‖z‖^2 := by
    simp only [v,beta_weight_sq (hw _)]
    exact h.column t hw hY hL hl z
  simp only [← beta_weight_sq (hw _)]
  refine azPulseColumn (v:=v) (p:=fun _ => p) hM hq hq' hs ?_ ?_
    (mul_nonneg hL (sq_nonneg _)) hv
  · intro i r
    simp only [v,smul_comm _ (Real.sqrt (w i):ℂ)]
    exact ((Real.sqrt (w i):ℂ) • ContinuousLinearMap.id ℂ H).integrable_comp
      (h.shift_int (hY i) (azFlat p q (2*q) hq.le (by linarith)) z r)
  intro i r
  simp only [v,smul_comm _ (Real.sqrt (w i):ℂ),integral_smul]
  exact congrArg (fun y : H => (Real.sqrt (w i):ℂ) • y)
    (h.shift_eq (hY i) _ (h.packet_fixed (hY i) (hb i) hq) z r)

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

theorem BetaSource.moving (h : BetaSource d e)
    {Y : ℝ → H →L[ℂ] H} (hY : ∀ i, Y i ∈ (freqB S x))
    (hb : ∀ i, h.band p q (Y i)) (hq : 0 < q) (hq' : q ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ i, M < |i| → Y i = 0) (hL : 0 ≤ L) :
    BetaMovingRow h Y L ((Real.exp M)^2 * ((azEnvelopeMass M)^2 * L)) := by
  intro J hJ s w hw hl z
  have hc := h.packet_column (Y := fun i => star (Y (s i)))
    (fun i => star_mem (hY _)) (fun i => (hb (s i)).star) hq hq' hw hM
    (fun i => azClipNorm hM (s i)) hL hl z
  rw [mul_assoc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [h.map_star _ (hY _),mul_left_comm (w i)]
  by_cases hi : |s i| ≤ M
  · rw [azClip,if_pos hi]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ((le_abs_self _).trans hi)) _)
      (mul_nonneg (hw _) (sq_nonneg _))
  simp only [hs _ (lt_of_not_ge hi),star_zero,h.zero_on,zero_apply,norm_zero,
    zero_pow two_ne_zero,mul_zero,le_refl]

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

theorem beta_distance {M r q δ s : ℝ} (hr : |r|+2 ≤ M) (hq : q≤1) (hδ : δ≤1)
    (hs : M < |s|) : q+δ < |s-r| := by
  have ht := abs_add_le (s-r) r
  rw [sub_add_cancel] at ht
  linarith

theorem BetaSource.moving_spin (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (ha' : AzBand d.m (Metric.closedBall r q) (a x))
    (hb : h.band p q a) (hq : 0 < q) (hq' : q ≤ 1)
    {M : ℝ} (hM : |r|+2 ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1) (t : ℝ) :
    BetaMovingRow h (fun s => azFilter d.freq_system (azTranslate (azNarrow δ hδ) s)
        (d.spin t a)) (‖a‖^2+1)
      ((Real.exp M)^2 * ((azEnvelopeMass M)^2 * (‖a‖^2+1))) := by
  have hm : 0 ≤ M := le_trans (by positivity) hM
  exact h.moving (fun s => azFilterMem d.freq_system _ (d.freq_system.stable t _ ha))
    (fun s => StandardModular.packet_band ha hb _ _) hq hq' hm
    (fun s hs => d.packet_zero ha ha' t s hδ (beta_distance hM hq' hδ' hs)) (by positivity)

end PureSW
end
