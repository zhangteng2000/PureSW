import SWStart.BetaFlat
import SWStart.PacketSample

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
open MeasureTheory
variable {S : Set (H →L[ℂ] H)} {x : H} {a e : H →L[ℂ] H} {r s p q L : ℝ}
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {h : BetaSource d e}
  {k : AzTransfer}

variable {ι : Type*} [Fintype ι]

def betaGram (w : ι → ℝ) (Y : ι → H →L[ℂ] H) :=
  ∑ i, w i • (star (Y i) * Y i)

theorem betaGram_val (w : ι → ℝ) (Y : ι → H →L[ℂ] H) (z : H) :
    azQForm z (betaGram w Y) = ∑ i, w i * ‖Y i z‖^2 := by
  simp only [betaGram,map_sum,_root_.map_smul,azQFormApply,smul_eq_mul]

theorem betaGram_norm {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Y : ι → H →L[ℂ] H}
    (hL : 0 ≤ L) (hl : ∀ z, (∑ i, w i * ‖Y i z‖^2) ≤ L * ‖z‖^2) :
    ‖betaGram w Y‖ ≤ L := by
  have ha : IsSelfAdjoint (betaGram w Y) := by
    simp only [IsSelfAdjoint,betaGram,star_sum,star_smul,star_trivial,star_mul,star_star]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hL
  intro y z hy hz
  let G := betaGram w Y
  have hh (v : H) : 0 ≤ (⟪v,G v⟫_ℂ).re ∧ (⟪v,G v⟫_ℂ).re ≤ L*‖v‖^2 := by
    change 0 ≤ azQForm v (betaGram w Y) ∧ azQForm v (betaGram w Y) ≤ _
    rw [betaGram_val]
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (sq_nonneg _),hl v⟩
  have hx := (hh (y-z)).1
  have hu : ⟪y,G z⟫_ℂ = ⟪G y,z⟫_ℂ := (ha.isSymmetric y z).symm
  have hv : (⟪z,G y⟫_ℂ).re = (⟪G y,z⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) z (G y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hu,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hv] at hx
  have h₁ := (hh y).2
  have h₂ := (hh z).2
  rw [hy,one_pow,mul_one] at h₁
  rw [hz,one_pow,mul_one] at h₂
  change (⟪G y,z⟫_ℂ).re ≤ L
  linarith only [hx,h₁,h₂]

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

variable {ι : Type*} [Fintype ι]

theorem BetaSource.sum (h : BetaSource d e) (s : ℝ)
    (I : Finset ι) {Y : ι → H →L[ℂ] H} (hY : ∀ i, Y i ∈ (freqB S x)) :
    h.act s (∑ i ∈ I, Y i) = ∑ i ∈ I, h.act s (Y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,h.zero_on]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      h.map_add _ (hY i) ((freqB S x).sum_mem fun j _ => hY j),ih]

theorem BetaSource.gram (h : BetaSource d e) (t : ℝ) (w : ι → ℝ)
    {Y : ι → H →L[ℂ] H} (hY : ∀ i, Y i ∈ (freqB S x)) :
    h.act t (betaGram w Y) = betaGram w (fun i => h.act t (Y i)) := by
  have hs (i : ι) := (freqB S x).mul_mem (show star (Y i) ∈ (freqB S x) from star_mem (hY i)) (hY i)
  have hm (i : ι) : w i • (star (Y i) * Y i) ∈ (freqB S x) := by
    rw [← Complex.coe_smul]
    exact (freqB S x).smul_mem (hs i) _
  unfold betaGram
  rw [h.sum _ _ hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.coe_smul,h.map_smul _ (hs i),h.map_mul _ (star_mem (hY i)) (hY i),
    h.map_star _ (hY i),Complex.coe_smul]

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

theorem BetaSource.column (h : BetaSource d e) (t : ℝ) {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Y : ι → H →L[ℂ] H} (hY : ∀ i, Y i ∈ (freqB S x))
    (hL : 0 ≤ L) (hl : ∀ z, (∑ i, w i * ‖Y i z‖^2) ≤ L * ‖z‖^2)
    (z : H) : (∑ i, w i * ‖h.act t (Y i) z‖^2) ≤ L * ‖z‖^2 := by
  have hm : betaGram w Y ∈ (freqB S x) := (freqB S x).sum_mem fun i _ => by
    rw [← Complex.coe_smul]
    exact (freqB S x).smul_mem ((freqB S x).mul_mem (show star (Y i) ∈ (freqB S x) from star_mem (hY i)) (hY i)) _
  rw [← betaGram_val w (fun i => h.act t (Y i)),← h.gram t w hY]
  refine (le_abs_self _).trans ((azQFormBound z _).trans ?_)
  rw [h.norm_act _ hm,mul_comm L]
  exact mul_le_mul_of_nonneg_left (betaGram_norm hw hL hl) (sq_nonneg _)

end PureSW
end
