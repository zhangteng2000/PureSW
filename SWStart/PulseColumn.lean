import SWStart.PulseEnvelope

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azWeightedColumn {ι : Type*} [Fintype ι] {a : ι → ℝ → H} {w : ι → ℝ → ℂ}
    (hi : ∀ i, Integrable (fun t => w i t • a i t)) {b : ℝ → ℝ} (hb : Integrable b)
    (hn : ∀ t, 0 ≤ b t) (hw : ∀ i t, ‖w i t‖ ≤ b t) {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ t, ∑ i, ‖a i t‖^2 ≤ C) :
    ∑ i, ‖∫ t, w i t • a i t‖^2 ≤ (∫ t, b t)^2 * C := by
  refine azIntegralColumn _ hi _ hb hc ?_
  intro t
  rw [← Real.sqrt_sq (hn t),← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha t) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw i t) _) (sq_nonneg _)

theorem azPulseRecover {v : ℝ → H} {g : AzTransfer}
    (h : ∀ s, v s = ∫ t, g.w t • v (s+t)) (s : ℝ) :
    v s = ∫ t, g.w (t-s) • v t := by
  have he := azShiftIntegral s (fun t => g.w t • v (s+t))
  simpa only [show ∀ t : ℝ, s + (t-s) = t by intro t; ring] using (h s).trans he.symm

theorem azPulseResidue {v : ℝ → H} {g : AzTransfer}
    (hi : ∀ s, Integrable (fun t => g.w t • v (s+t)))
    (h : ∀ s, v s = ∫ t, g.w t • v (s+t)) (p s : ℝ) :
    v s - azChar p s • v 0 =
       ∫ t, (g.w (t-s) - azChar p s * g.w t) • v t := by
  have hk : Integrable (fun t => g.w (t-s) • v t) := by
    simpa only [show ∀ t : ℝ, s + (t-s) = t by intro t; ring] using azShiftInt s (hi s)
  have hl : Integrable (fun t => g.w t • v t) := by simpa using hi 0
  rw [azPulseRecover h s,h 0]
  simp only [sub_smul,mul_smul,zero_add]
  have hm : Integrable (fun t => azChar p s • (g.w t • v t)) :=
    (azChar p s • ContinuousLinearMap.id ℂ H).integrable_comp hl
  rw [integral_sub hk hm,integral_smul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azEnvelopePos {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1) (t : ℝ) :
    0 ≤ azEnvelope M δ t :=
  (norm_nonneg _).trans (azEnvelopeBound hδ hδ' (s := 0) (by simpa using hM) 0 t)

theorem azEnvelopeErrPos {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1) (t : ℝ) :
    0 ≤ azEnvelopeErr M δ t :=
  (norm_nonneg _).trans (azEnvelopeErrBound hδ hδ' (s := 0) (by simpa using hM) 0 t)

theorem azPulseColumn {ι : Type*} [Fintype ι] {v : ι → ℝ → H}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s p : ι → ℝ} (hs : ∀ i, |s i| ≤ M)
    (hi : ∀ i r, Integrable (fun t =>
      (azFlat (p i) δ (2*δ) hδ.le (by linarith)).w t • v i (r+t)))
    (h : ∀ i r, v i r = ∫ t, (azFlat (p i) δ (2*δ) hδ.le (by linarith)).w t • v i (r+t))
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ t, ∑ i, ‖v i t‖^2 ≤ C) :
    ∑ i, ‖v i (s i)‖^2 ≤ (azEnvelopeMass M)^2 * C := by
  let g := fun i => azFlat (p i) δ (2*δ) hδ.le (by linarith)
  let w := fun i t => (g i).w (t-s i)
  have hw (i : ι) : Integrable (fun t => w i t • v i t) := by
    simpa only [show ∀ t : ℝ, s i + (t-s i) = t by intro t; ring] using
      azShiftInt (s i) (hi i (s i))
  have he (i : ι) : v i (s i) = ∫ t, w i t • v i t :=
    azPulseRecover (g := g i) (h i) (s i)
  simp only [he]
  rw [← azEnvelopeVal M hδ]
  exact azWeightedColumn (w := w) (a := v) hw (azEnvelopeInt M hδ)
    (azEnvelopePos hM hδ hδ') (fun i t => azEnvelopeBound hδ hδ' (hs i) (p i) t) hc ha

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPulseErrorColumn {ι : Type*} [Fintype ι] {v : ι → ℝ → H}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s p : ι → ℝ} (hs : ∀ i, |s i| ≤ M)
    (hi : ∀ i r, Integrable (fun t =>
      (azFlat (p i) δ (2*δ) hδ.le (by linarith)).w t • v i (r+t)))
    (h : ∀ i r, v i r = ∫ t, (azFlat (p i) δ (2*δ) hδ.le (by linarith)).w t • v i (r+t))
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ t, ∑ i, ‖v i t‖^2 ≤ C) :
    ∑ i, ‖v i (s i) - azChar (p i) (s i) • v i 0‖^2 ≤ (∫ t, azEnvelopeErr M δ t)^2 * C := by
  let g := fun i => azFlat (p i) δ (2*δ) hδ.le (by linarith)
  let w := fun i t => (g i).w (t-s i) - azChar (p i) (s i) * (g i).w t
  have hw (i : ι) : Integrable (fun t => w i t • v i t) := by
    have h₁ : Integrable (fun t => (g i).w (t-s i) • v i t) := by
      simpa only [show ∀ t : ℝ, s i + (t-s i) = t by intro t; ring] using
        azShiftInt (s i) (hi i (s i))
    have h₂ : Integrable (fun t => (g i).w t • v i t) := by simpa only [zero_add] using hi i 0
    simp only [w,sub_smul,mul_smul]
    exact h₁.sub ((azChar (p i) (s i) • ContinuousLinearMap.id ℂ H).integrable_comp h₂)
  have he (i : ι) : v i (s i) - azChar (p i) (s i) • v i 0 = ∫ t, w i t • v i t :=
    azPulseResidue (g := g i) (hi i) (h i) (p i) (s i)
  simp only [he]
  exact azWeightedColumn (w := w) (a := v) hw (azEnvelopeErrInt hM hδ)
    (azEnvelopeErrPos hM hδ hδ') (fun i t => azEnvelopeErrBound hδ hδ' (hs i) (p i) t) hc ha

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azClip (M s : ℝ) := if |s| ≤ M then s else 0

theorem azClipNorm {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |azClip M s| ≤ M := by
  unfold azClip
  split
  · assumption
  · rwa [abs_zero]

theorem azPulseBoundFamily {ι : Type*} [Fintype ι] (A : ι → AzFamily H)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s p : ι → ℝ} (hs : ∀ i, M < |s i| → ∀ r, (A i).T r = 0)
    (h : ∀ i r y, (A i).T r y =
      ∫ t, (azFlat (p i) δ (2*δ) hδ.le (by linarith)).w t • (A i).T (r+t) y)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ t y, ∑ i, ‖(A i).T t y‖^2 ≤ C * ‖y‖^2)
    (y : H) : ∑ i, ‖(A i).T (s i) y‖^2 ≤ (azEnvelopeMass M)^2 * (C * ‖y‖^2) := by
  have he (i : ι) : (A i).T (s i) = (A i).T (azClip M (s i)) := by
    unfold azClip
    split
    · rfl
    · next hh => rw [hs i (not_le.mp hh),hs i (not_le.mp hh)]
  simp only [he]
  refine azPulseColumn (v := fun i t => (A i).T t y) (p := p) hM hδ hδ'
    (s := fun i => azClip M (s i)) (fun i => azClipNorm hM _) ?_
    (fun i r => h i r y) (mul_nonneg hc (sq_nonneg _)) (fun t => ha t y)
  intro i r
  exact (azFlat (p i) δ (2*δ) hδ.le (by linarith)).int.smul_bdd
    ((A i).bound * ‖y‖) (((A i).cont y).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun t => (A i).norm (r+t) y))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPulseBoundResidual {ι : Type*} [Fintype ι] (A : AzFamily H)
    {M δ p : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ r y, A.T r y =
      ∫ t, (azFlat p δ (2*δ) hδ.le (by linarith)).w t • A.T (r+t) y)
    {s : ι → ℝ} {y : ι → H} (hs : ∀ i, M < |s i| → y i = 0) :
    ∑ i, ‖A.T (s i) (y i) - azChar p (s i) • A.T 0 (y i)‖^2 ≤
      (∫ t, azEnvelopeErr M δ t)^2 * (A.bound^2 * ∑ i, ‖y i‖^2) := by
  have he (i : ι) :
      A.T (s i) (y i) - azChar p (s i) • A.T 0 (y i) =
      A.T (azClip M (s i)) (y i) - azChar p (azClip M (s i)) • A.T 0 (y i) := by
    unfold azClip
    split
    · rfl
    · next hh => simp only [hs i (not_le.mp hh),map_zero,smul_zero]
  simp only [he]
  refine azPulseErrorColumn (v := fun i t => A.T t (y i)) (p := fun _ => p) hM hδ hδ'
    (s := fun i => azClip M (s i)) (fun i => azClipNorm hM _) ?_
    (fun i r => h r (y i)) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) ?_
  · intro i r
    exact (azFlat p δ (2*δ) hδ.le (by linarith)).int.smul_bdd
      (A.bound * ‖y i‖) ((A.cont (y i)).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun t => A.norm (r+t) _))
  · intro t
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (A.norm t (y i)) 2).trans_eq (mul_pow _ _ _)

end PureSW
end
