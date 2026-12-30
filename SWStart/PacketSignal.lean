import SWStart.PacketSample

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azNarrow (δ : ℝ) (hδ : 0 < δ) : AzTransfer := azWindow 0 δ le_rfl hδ

def azWindowVol (g : AzTransfer) : ℝ := ∫ t, ‖g.w t‖^2

def AzWindowRegular (g : AzTransfer) : Prop :=
  (∃ B, ∀ t, ‖g.w t‖ ≤ B) ∧ (∀ t, t ≠ 0 → ContinuousAt g.w t)

theorem azWindowVolInt {g : AzTransfer} (hg : AzWindowRegular g) :
    Integrable (fun t => ‖g.w t‖^2) := by
  obtain ⟨B,hB⟩ := hg.1
  exact azSquareInt g.int hB

theorem azWindowRegularConj {g : AzTransfer} (hg : AzWindowRegular g) :
    AzWindowRegular (azConjTransfer g) := by
  obtain ⟨B,hB⟩ := hg.1
  refine ⟨⟨B,fun t => ?_⟩,fun t ht => (hg.2 t ht).star⟩
  change ‖star (g.w t)‖ ≤ B
  rw [norm_star]; exact hB t

theorem azWindowVolConj (g : AzTransfer) :
    azWindowVol (azConjTransfer g) = azWindowVol g := by
  change (∫ t, ‖star (g.w t)‖^2) = _
  simp only [norm_star]
  rfl

theorem azNarrowWeight {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (azNarrow δ hδ).w t = ((δ * azSincMass:ℝ):ℂ)⁻¹ * (azSinc δ t:ℂ) := by
  change (((δ-0)*azSincMass:ℝ):ℂ)⁻¹ * ((azSinc δ t:ℂ)-(azSinc 0 t:ℂ)) = _
  simp [azSinc]

theorem azNarrowRegular {δ : ℝ} (hδ : 0 < δ) : AzWindowRegular (azNarrow δ hδ) := by
  constructor
  · refine ⟨‖((δ * azSincMass:ℝ):ℂ)⁻¹‖ * (2*δ^2),fun t => ?_⟩
    rw [azNarrowWeight,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (azSincBound δ t) (norm_nonneg _)
  · intro t ht
    have he : (azNarrow δ hδ).w =
        fun t => ((δ * azSincMass:ℝ):ℂ)⁻¹ * (azSinc δ t:ℂ) := funext (azNarrowWeight hδ)
    rw [he]
    unfold azSinc
    fun_prop (disch := positivity)

theorem azNarrowVolPos {δ : ℝ} (hδ : 0 < δ) : 0 < azWindowVol (azNarrow δ hδ) := by
  let f := fun t => ‖(azNarrow δ hδ).w t‖^2
  let t := Real.pi / δ
  have ht : t ≠ 0 := by unfold t; positivity
  have hc : ContinuousAt f t := ((azNarrowRegular hδ).2 t ht).norm.pow _
  have hn : f t ≠ 0 := by
    unfold f
    rw [azNarrowWeight,azSinc,show δ*t = Real.pi by unfold t; field_simp,Real.cos_pi]
    have h := azSincMassPos
    simp only [ne_eq,pow_eq_zero_iff (by norm_num : 2 ≠ 0),norm_eq_zero]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hm : t ∈ interior (Function.support f) := by
    rw [mem_interior_iff_mem_nhds]
    exact hc.eventually (isOpen_ne.mem_nhds hn)
  apply (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _)
    (azWindowVolInt (azNarrowRegular hδ))).mpr
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨_,hm⟩) (measure_mono interior_subset)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem azEnergyBatchInt {f : ι → ℝ → H} (h : ∀ i, Integrable (f i)) (r : ℝ) :
    Integrable (fun s => azFejer r s * ∑ i, ‖azHFT (f i) s‖^2) := by
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => azEnergyInt (h i) _

theorem azEnergyBatchEq {f : ι → ℝ → H} (h : ∀ i, Integrable (f i)) (r : ℝ) :
    (∫ s, azFejer r s * ∑ i, ‖azHFT (f i) s‖^2) =
      ∑ i, ∫ s, azFejer r s * ‖azHFT (f i) s‖^2 := by
  simp only [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => azEnergyInt (h i) _

theorem azEnergyBatchBound {f : ι → ℝ → H} (h : ∀ i, Integrable (f i))
    {b : ι → ℝ} (hb : ∀ i t, ‖f i t‖ ≤ b i) {r : ℝ} (hr : 0 < r) :
    (∫ s, azFejer r s * ∑ i, ‖azHFT (f i) s‖^2) ≤ ∫ t, ∑ i, ‖f i t‖^2 := by
  rw [azEnergyBatchEq h,integral_finsetSum _ (fun i _ => azSquareInt (h i) (hb i))]
  exact Finset.sum_le_sum fun i _ => azEnergyBound (h i) (hb i) hr

theorem azEnergyBatchLim {f : ι → ℝ → H} (h : ∀ i, Integrable (f i))
    {b : ι → ℝ} (hb : ∀ i t, ‖f i t‖ ≤ b i)
    (hc : ∀ i t, t ≠ 0 → ContinuousAt (f i) t) :
    Tendsto (fun r => ∫ s, azFejer r s * ∑ i, ‖azHFT (f i) s‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t, ∑ i, ‖f i t‖^2)) := by
  simp only [azEnergyBatchEq h]
  rw [integral_finsetSum _ (fun i _ => azSquareInt (h i) (hb i))]
  exact tendsto_finset_sum _ fun i _ => azEnergyLimit (h i) (hb i) (hc i)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

open MeasureTheory

def azSignal (d : AzSystem m R x) (g : AzTransfer) (A : H →L[ℂ] H) (y : H) (t : ℝ) :=
  g.w t • m.U t (A (m.U (-t) y))

theorem azSignalInt (d : AzSystem m R x) (g : AzTransfer) (A : H →L[ℂ] H) (y : H) :
    Integrable (azSignal d g A y) := azFilterInt d g A y

theorem azSignalBound (d : AzSystem m R x) (g : AzTransfer) (A : H →L[ℂ] H) (y : H)
    {B : ℝ} (hb : ∀ t, ‖g.w t‖ ≤ B) (t : ℝ) :
    ‖azSignal d g A y t‖ ≤ B * (‖A‖ * ‖y‖) := by
  rw [azSignal,norm_smul]
  exact mul_le_mul (hb t) ((azOrbit m d.dense A).norm t y) (norm_nonneg _)
    ((norm_nonneg _).trans (hb t))

theorem azSignalCont (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : H →L[ℂ] H) (y : H) (t : ℝ) (ht : t ≠ 0) :
    ContinuousAt (azSignal d g A y) t :=
  (hg.2 t ht).smul (((azOrbit m d.dense A).cont y).continuousAt)

theorem azSignalFT (d : AzSystem m R x) (g : AzTransfer)
    (A : H →L[ℂ] H) (y : H) (s : ℝ) :
    azHFT (azSignal d g A y) s = azFilter d (azTranslate g s) A y := by
  rw [azHFT,azFilterApply]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change azChar (-t) s • (g.w t • _) = (g.w t * azChar (-s) t) • _
  rw [← mul_smul,mul_comm,show azChar (-t) s = azChar (-s) t by
    rw [azChar,azChar,neg_mul,neg_mul,mul_comm t s]]

def azDifference (d : AzSystem m R x) (g : AzTransfer) (A a : H →L[ℂ] H) (t : ℝ) :=
  azSignal d g A (a x) t - a (azSignal d g A x t)

theorem azDifferenceInt (d : AzSystem m R x) (g : AzTransfer) (A a : H →L[ℂ] H) :
    Integrable (azDifference d g A a) :=
  (azSignalInt d g A (a x)).sub (a.integrable_comp (azSignalInt d g A x))

theorem azDifferenceCont (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a : H →L[ℂ] H) (t : ℝ) (ht : t ≠ 0) :
    ContinuousAt (azDifference d g A a) t :=
  (azSignalCont d hg A (a x) t ht).sub
    (a.continuous.continuousAt.comp (azSignalCont d hg A x t ht))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

open MeasureTheory

theorem azDifferenceBound (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a : H →L[ℂ] H) : ∃ B, ∀ t, ‖azDifference d g A a t‖ ≤ B := by
  obtain ⟨b,hb⟩ := hg.1
  refine ⟨b * (‖A‖ * ‖a x‖) + ‖a‖ * (b * (‖A‖ * ‖x‖)),fun t => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add (azSignalBound d g _ _ hb t)
    ((a.le_opNorm _).trans ?_))
  exact mul_le_mul_of_nonneg_left (azSignalBound d g _ _ hb t) (norm_nonneg _)

theorem azDifferenceFT (d : AzSystem m R x) (g : AzTransfer) (A a : H →L[ℂ] H) (s : ℝ) :
    azHFT (azDifference d g A a) s =
      (azFilter d (azTranslate g s) A * a - a * azFilter d (azTranslate g s) A) x := by
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,← azSignalFT,← azSignalFT]
  have h₁ := azHFTInt (azSignalInt d g A (a x)) s
  have h₂ := azHFTInt (azSignalInt d g A x) s
  unfold azHFT
  rw [← a.integral_comp_comm h₂,← integral_sub h₁ (a.integrable_comp h₂)]
  simp only [azDifference,smul_sub,map_smul]


end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem azColumnSignalSum (d : AzSystem m R x) (g : AzTransfer) {A : ι → H →L[ℂ] H}
    (ha : ∀ y, ∑ i, ‖A i y‖^2 = ‖y‖^2) (y : H) (t : ℝ) :
    ∑ i, ‖azSignal d g (A i) y t‖^2 = ‖g.w t‖^2 * ‖y‖^2 := by
  simp only [azSignal,norm_smul,unitary_preserves_norm (m.unitary t),mul_pow,← Finset.mul_sum,
    ha,unitary_preserves_norm (m.unitary (-t))]

theorem azColumnEnergy (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    {A : ι → H →L[ℂ] H} (ha : ∀ y, ∑ i, ‖A i y‖^2 = ‖y‖^2)
    {r : ℝ} (hr : 0 < r) (y : H) :
    (∫ s, azFejer r s * ∑ i, ‖azFilter d (azTranslate g s) (A i) y‖^2) ≤
      azWindowVol g * ‖y‖^2 := by
  obtain ⟨B,hB⟩ := hg.1
  have hh := azEnergyBatchBound (fun i => azSignalInt d g (A i) y)
    (b := fun i => B * (‖A i‖ * ‖y‖))
    (fun i => azSignalBound d g (A i) y hB) hr
  simp only [azSignalFT,azColumnSignalSum d g ha] at hh
  rw [integral_mul_const] at hh
  exact hh

theorem azColumnEnergyReverse (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    {A : ι → H →L[ℂ] H} (ha : ∀ y, ∑ i, ‖A i y‖^2 = ‖y‖^2)
    {r : ℝ} (hr : 0 < r) (y : H) :
    (∫ s, azFejer r s * ∑ i, ‖azFilter d (azTranslate (azConjTransfer g) (-s)) (A i) y‖^2) ≤
      azWindowVol g * ‖y‖^2 := by
  have hint := azEnergyBatchInt (fun i => azSignalInt d (azConjTransfer g) (A i) y) r
  have he := azReverseInt hint
  simp only [azFejerNeg,azSignalFT] at he
  rw [he,← azWindowVolConj g]
  exact azColumnEnergy d (azWindowRegularConj hg) ha hr y


end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

variable {ι K : Type*} [Fintype ι] [Fintype K]

def azScale (q M : ℝ) : ℂ := (Real.sqrt (q/M):ℂ)

theorem azScaleNorm {q M : ℝ} (hq : 0 ≤ q) (hm : 0 < M) (y : H) :
    ‖azScale q M • y‖^2 = (q/M) * ‖y‖^2 := by
  rw [norm_smul,mul_pow,azScale,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (div_nonneg hq hm.le)]

theorem azScaleSum {q : K → ℝ} {M : ℝ} (hq : ∀ k, 0 ≤ q k) (hm : 0 < M)
    (y : K → ι → H) :
    (∑ j : K × ι, ‖azScale (q j.1) M • y j.1 j.2‖^2) =
      (∑ k, q k * ∑ i, ‖y k i‖^2) / M := by
  rw [Fintype.sum_prod_type]
  simp only [azScaleNorm (hq _) hm,← Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem azScaleBand {s a : ℝ} {y : H} (h : AzBand m (Metric.closedBall s a) y)
    (c : ℂ) : AzBand m (Metric.closedBall s a) (c • y) := by
  intro f hf
  rw [map_smul,h f hf,smul_zero]

theorem azScaleComm (A a : H →L[ℂ] H) (x : H) (c : ℂ) :
    (c • A * a - a * (c • A)) x = c • ((A * a - a * A) x) := by
  simp only [sub_apply,mul_apply_eq_comp,smul_apply,map_smul,smul_sub]

theorem azScaleCompanion (d : StandardModular R x) {A B : H →L[ℂ] H}
    (h : B x = d.j.J (A x)) (q M : ℝ) :
    (azScale q M • B) x = d.j.J ((azScale q M • A) x) := by
  rw [smul_apply,smul_apply,h,d.j.conj]
  simp [azScale,Complex.star_def]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azNarrowBand (d : AzSystem m R x) {δ : ℝ} (hδ : 0 < δ) (A : H →L[ℂ] H) (s : ℝ) :
    AzBand m (Metric.closedBall s δ)
      (azFilter d (azTranslate (azNarrow δ hδ) s) A x) :=
  azFilterBand d _ _ (azFlatZero s le_rfl hδ)

theorem azNarrowConjBand (d : AzSystem m R x) {δ : ℝ} (hδ : 0 < δ) (A : H →L[ℂ] H) (s : ℝ) :
    AzBand m (Metric.closedBall (-s) δ)
      (azFilter d (azTranslate (azConjTransfer (azNarrow δ hδ)) (-s)) A x) := by
  apply azFilterBand
  intro t ht
  change star ((azWindow 0 δ le_rfl hδ).f (-(t- -s))) = 0
  rw [Metric.mem_closedBall,Real.dist_eq] at ht
  rw [azWindowZero le_rfl hδ (show δ ≤ |-(t- -s)| by rw [abs_neg]; exact (not_le.mp ht).le),
    star_zero]

theorem azNarrowMono {s δ : ℝ} (hδ : δ ≤ 1) {y : H}
    (h : AzBand m (Metric.closedBall s δ) y) : AzBand m (Metric.closedBall s 1) y := by
  intro f hf
  exact h f (fun t ht hu => hf t ht (Metric.closedBall_subset_closedBall hδ hu))

theorem azPacketNorm {K ι : Type*} [Fintype K] [Fintype ι] {M ε : ℝ}
    (hm : 0 < M) (he : ε ≤ M) {q : K → ℝ} (hq : ∀ k, 0 ≤ q k)
    {A : K → ι → H →L[ℂ] H}
    (ha : ∀ y, (∑ k, q k * ∑ i, ‖A k i y‖^2) ≤ (M+ε)*‖y‖^2)
    (y : H) :
    (∑ j : K × ι, ‖(azScale (q j.1) M • A j.1 j.2) y‖^2) ≤ 2 * ‖y‖^2 := by
  simp only [smul_apply]
  rw [azScaleSum hq hm (fun k i => A k i y),div_le_iff₀ hm]
  exact (ha y).trans ((mul_le_mul_of_nonneg_right (add_le_add (le_refl M) he)
    (sq_nonneg _)).trans_eq (by ring))

end PureSW
end
