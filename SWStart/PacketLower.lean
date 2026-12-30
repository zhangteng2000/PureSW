import SWStart.PacketSignal
import SWStart.PacketInterface

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azLimitIcc {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun M : ℝ => ∫ t in Icc (-M) M, f t) atTop (𝓝 (∫ t, f t)) := by
  simp only [← integral_indicator measurableSet_Icc]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (F := fun M : ℝ => (Icc (-M) M).indicator f) _ _ hf.norm
  · apply ae_of_all
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with M hM
    exact (Set.indicator_of_mem (show t ∈ Icc (-M) M from abs_le.mp hM) f).symm
  · exact Eventually.of_forall fun M => (hf.indicator measurableSet_Icc).aestronglyMeasurable
  · apply Eventually.of_forall
    intro M
    apply ae_of_all
    intro t
    by_cases ht : t ∈ Icc (-M) M
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,norm_zero]; exact norm_nonneg _

theorem azHalfMass {f : ℝ → ℝ} (hf : Integrable f) (hp : 0 < ∫ t, f t) :
    ∃ M : ℝ, 0 < M ∧ (∫ t, f t)/2 < ∫ t in Icc (-M) M, f t := by
  exact ((eventually_gt_atTop (0:ℝ)).and
    ((azLimitIcc hf).eventually (lt_mem_nhds (half_lt_self hp)))).exists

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

def azWeightedDiff (d : AzSystem m R x) (g : AzTransfer) (A a p : H →L[ℂ] H) (t : ℝ) :=
  p (azDifference d g A a t)

theorem azWeightedInt (d : AzSystem m R x) (g : AzTransfer) (A a p : H →L[ℂ] H) :
    Integrable (azWeightedDiff d g A a p) := p.integrable_comp (azDifferenceInt d g A a)

theorem azSignalPairBound (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a p : H →L[ℂ] H) : ∃ B, ∀ t, ‖azWeightedDiff d g A a p t‖ ≤ B := by
  obtain ⟨b,hb⟩ := azDifferenceBound d hg A a
  exact ⟨‖p‖ * b,fun t => (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))⟩

theorem azWeightedCont (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a p : H →L[ℂ] H) (t : ℝ) (ht : t ≠ 0) :
    ContinuousAt (azWeightedDiff d g A a p) t :=
  p.continuous.continuousAt.comp (azDifferenceCont d hg A a t ht)

theorem azWeightedFT (d : AzSystem m R x) (g : AzTransfer) (A a p : H →L[ℂ] H) (s : ℝ) :
    azHFT (azWeightedDiff d g A a p) s =
      p ((azFilter d (azTranslate g s) A * a - a * azFilter d (azTranslate g s) A) x) := by
  rw [← azDifferenceFT]
  have hs := azHFTInt (azDifferenceInt d g A a) s
  unfold azHFT
  rw [← p.integral_comp_comm hs]
  simp only [azWeightedDiff,map_smul]

theorem azWeightedNorm (d : AzSystem m R x) (g : AzTransfer) (A a p : H →L[ℂ] H)
    (hp : ∀ t, Commute p (m.U t)) (t : ℝ) :
    ‖azWeightedDiff d g A a p t‖^2 =
      ‖g.w t‖^2 * ‖p ((A * azBack m a t - azBack m a t * A) x)‖^2 := by
  have he : m.U (-t) * m.U t = 1 := by
    rw [← m.star_U]
    exact (m.unitary t).1
  unfold azWeightedDiff azDifference azSignal azBack
  rw [d.fixed,map_smul,← smul_sub,map_smul,norm_smul,mul_pow]
  congr 1
  rw [← unitary_preserves_norm (m.unitary (-t)) (p _),← mul_apply_eq_comp,
    ← (hp (-t)).eq,mul_apply_eq_comp,map_sub (m.U (-t)),← mul_apply_eq_comp,he]
  simp only [sub_apply,mul_apply_eq_comp,d.fixed]
  rfl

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

def azTimeCost (m : AzCalculus D F) (g : AzTransfer)
    (A : ι → H →L[ℂ] H) (a p : H →L[ℂ] H) (x : H) : ℝ :=
  ∫ t, ‖g.w t‖^2 * ∑ i, ‖p ((A i * azBack m a t - azBack m a t * A i) x)‖^2

theorem azDifferenceLimit (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : ι → H →L[ℂ] H) (a p : H →L[ℂ] H) (hp : ∀ t, Commute p (m.U t)) :
    Tendsto (fun r => ∫ s, azFejer r s * ∑ i, ‖azHFT (azWeightedDiff d g (A i) a p) s‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (azTimeCost m g A a p x)) := by
  choose B hB using fun i => azSignalPairBound d hg (A i) a p
  have ht := azEnergyBatchLim (fun i => azWeightedInt d g (A i) a p) hB
    (fun i => azWeightedCont d hg (A i) a p)
  simpa only [azWeightedNorm d g _ a p hp,← Finset.mul_sum,azTimeCost] using ht

theorem azTimeCostInt (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : ι → H →L[ℂ] H) (a p : H →L[ℂ] H) (hp : ∀ t, Commute p (m.U t)) :
    Integrable (fun t => ‖g.w t‖^2 * ∑ i,
      ‖p ((A i * azBack m a t - azBack m a t * A i) x)‖^2) := by
  choose B hB using fun i => azSignalPairBound d hg (A i) a p
  have ht := integrable_finsetSum Finset.univ
    (fun i _ => azSquareInt (azWeightedInt d g (A i) a p) (hB i))
  simpa only [azWeightedNorm d g _ a p hp,← Finset.mul_sum] using ht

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

theorem azPacketSampling (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    {A B : ι → H →L[ℂ] H} (a p : H →L[ℂ] H) (hp : ∀ t, Commute p (m.U t))
    (ha : ∀ y, ∑ i, ‖A i y‖^2 = ‖y‖^2)
    (hb : ∀ y, ∑ i, ‖B i y‖^2 = ‖y‖^2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s c : K → ℝ), (∀ k, 0 ≤ c k) ∧
      (∀ y, (∑ k, c k * ∑ i, ‖azFilter d (azTranslate g (s k)) (A i) y‖^2) ≤
        (azWindowVol g + ε) * ‖y‖^2) ∧
      (∀ y, (∑ k, c k * ∑ i,
         ‖azFilter d (azTranslate (azConjTransfer g) (-(s k))) (B i) y‖^2) ≤
        (azWindowVol g + ε) * ‖y‖^2) ∧
      azTimeCost m g A a p x ≤ (∑ k, c k * ∑ i,
        ‖p ((azFilter d (azTranslate g (s k)) (A i) * a -
          a * azFilter d (azTranslate g (s k)) (A i)) x)‖^2) + 2 * ε := by
  obtain ⟨r,hr,hl⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0)
    ((azDifferenceLimit d hg A a p hp).eventually (lt_mem_nhds
      (sub_lt_self (azTimeCost m g A a p x) hε)))).exists
  have hx (i : ι) (s : ℝ) :
      ‖azFilter d (azTranslate g s) (A i)‖ ≤ (∫ t, ‖g.w t‖) * ‖A i‖ := by
    simpa only [azTranslateNorm] using azFilterNorm d (azTranslate g s) (A i)
  have hy (i : ι) (s : ℝ) :
      ‖azFilter d (azTranslate (azConjTransfer g) (-s)) (B i)‖ ≤
        (∫ t, ‖(azConjTransfer g).w t‖) * ‖B i‖ := by
    simpa only [azTranslateNorm] using azFilterNorm d (azTranslate (azConjTransfer g) (-s)) (B i)
  let v := fun i => azWeightedDiff d g (A i) a p
  obtain ⟨K,hK,s,c,hc,hX,hY,hZ⟩ := azSampleColumns
    (X := fun i s => azFilter d (azTranslate g s) (A i))
    (Y := fun i s => azFilter d (azTranslate (azConjTransfer g) (-s)) (B i))
    (v := fun i => azHFT (v i))
    (fun i => azFilterCont d g (A i))
    (fun i => (azFilterCont d (azConjTransfer g) (B i)).comp continuous_neg)
    (fun i => azHFTCont (azWeightedInt d g (A i) a p))
    (a := fun i => (∫ t, ‖g.w t‖) * ‖A i‖)
    (b := fun i => (∫ t, ‖(azConjTransfer g).w t‖) * ‖B i‖)
    (c := fun i => ∫ t, ‖v i t‖) hx hy (fun i => azHFTBound (v i))
    (azFejerInt r) (azFejerNonneg hr)
    (azColumnEnergy d hg ha hr) (azColumnEnergyReverse d hg hb hr) hε
  refine ⟨K,hK,s,c,hc,hX,hY,?_⟩
  have ht := le_trans hl.le hZ
  simp only [v,azWeightedFT] at ht
  linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azPacketReady (d : StandardModular R x)
    {P : StarSubalgebra ℂ (H →L[ℂ] H)} (e : AzSystem d.m P x) (hp : P ≤ R)
    {ι : Type*} [Fintype ι] {A B : ι → H →L[ℂ] H} (a p : H →L[ℂ] H) (he : ∀ t, Commute p (d.m.U t))
    (ha : ∀ i, A i ∈ P) (hb : ∀ i, B i ∈ P) (hj : ∀ i, B i x = d.j.J (A i x))
    (hA : ∀ y, ∑ i, ‖A i y‖^2 = ‖y‖^2)
    (hB : ∀ y, ∑ i, ‖B i y‖^2 = ‖y‖^2)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s : K × ι → ℝ) (Y : K × ι → H →L[ℂ] H),
      (∀ j, Y j ∈ P) ∧ (∀ j, AzBand d.m (Metric.closedBall (s j) δ) (Y j x)) ∧
      (∀ y, ∑ j, ‖Y j y‖^2 ≤ 2 * ‖y‖^2) ∧
      (∀ y, ∑ j, ‖(Real.exp (s j):ℂ) • (star (Y j) y)‖^2 ≤ azRowConst^2 * (2 * ‖y‖^2)) ∧
      azTimeCost d.m (azNarrow δ hδ) A a p x / azWindowVol (azNarrow δ hδ) ≤
        (∑ j, ‖p ((Y j * a - a * Y j) x)‖^2) + ε := by
  let g := azNarrow δ hδ
  let M := azWindowVol g
  have hM : 0 < M := azNarrowVolPos hδ
  let η := min M (ε*M/2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,s,q,hq,hX,hZ,hV⟩ := azPacketSampling e (azNarrowRegular hδ) a p he hA hB hη
  let X := fun k i => azFilter e (azTranslate g (s k)) (A i)
  let Z := fun k i => azFilter e (azTranslate (azConjTransfer g) (-(s k))) (B i)
  let Y := fun j : K × ι => azScale (q j.1) M • X j.1 j.2
  let W := fun j : K × ι => azScale (q j.1) M • Z j.1 j.2
  let u := fun j : K × ι => s j.1
  have hY (j) : Y j ∈ P := P.smul_mem (azFilterMem e _ (ha j.2)) _
  have hW (j) : W j ∈ P := P.smul_mem (azFilterMem e _ (hb j.2)) _
  have hj' (j) : W j x = d.j.J (Y j x) :=
    azScaleCompanion d (azFilteredCompanion d e g (s j.1) (hj j.2)) _ _
  have hYb (j) : AzBand d.m (Metric.closedBall (u j) δ) (Y j x) :=
    azScaleBand (azNarrowBand e hδ (A j.2) (s j.1)) _
  have hWb (j) : AzBand d.m (Metric.closedBall (-(u j)) δ) (W j x) :=
    azScaleBand (azNarrowConjBand e hδ (B j.2) (s j.1)) _
  have hYc := azPacketNorm (A := X) hM (min_le_left _ _) hq hX
  have hWc := azPacketNorm (A := Z) hM (min_le_left _ _) hq hZ
  have hR := azRowBoundTransfer d e hp hY hW hj'
    (fun j => azNarrowMono hδ' (hYb j)) (fun j => azNarrowMono hδ' (hWb j))
    (by norm_num : (0:ℝ) ≤ 2) hWc
  refine ⟨K,hK,u,Y,hY,hYb,hYc,hR,?_⟩
  simp only [Y,azScaleComm,map_smul]
  rw [azScaleSum hq hM (fun k i => p ((X k i * a - a * X k i) x))]
  change azTimeCost d.m g A a p x / M ≤ _
  rw [div_le_iff₀ hM,add_mul,div_mul_cancel₀ _ hM.ne']
  exact hV.trans (add_le_add le_rfl (show 2 * η ≤ ε*M by
    linarith [show η ≤ ε*M/2 from min_le_right _ _]))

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

theorem azPositiveSignal (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : ι → H →L[ℂ] H) (a p : H →L[ℂ] H) (hp : ∀ t, Commute p (m.U t))
    {γ M : ℝ} (hγ : 0 < γ) (hvol : 0 < azWindowVol g)
    (hm : azWindowVol g / 2 < ∫ t in Icc (-M) M, ‖g.w t‖^2)
    (hc : ∀ t ∈ Icc (-M) M, γ ≤ ∑ i, ‖p ((A i * azBack m a t - azBack m a t * A i) x)‖^2) :
    γ/2 ≤ azTimeCost m g A a p x / azWindowVol g := by
  have hi := azTimeCostInt d hg A a p hp
  rw [le_div_iff₀ hvol]
  calc
    _ = azWindowVol g / 2 * γ := by ring
    _ ≤ (∫ t in Icc (-M) M, ‖g.w t‖^2) * γ :=
      mul_le_mul_of_nonneg_right hm.le hγ.le
    _ = ∫ t in Icc (-M) M, ‖g.w t‖^2 * γ := (integral_mul_const _ _).symm
    _ ≤ ∫ t in Icc (-M) M, ‖g.w t‖^2 * ∑ i,
        ‖p ((A i * azBack m a t - azBack m a t * A i) x)‖^2 :=
      setIntegral_mono_on ((azWindowVolInt hg).mul_const γ).integrableOn hi.integrableOn
        measurableSet_Icc fun t ht => mul_le_mul_of_nonneg_left (hc t ht) (sq_nonneg _)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun t =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

variable {ι : Type*} [Fintype ι]

theorem azColumnUnit {A : ι → H →L[ℂ] H} (ha : (∑ i, star (A i) * A i) = 1)
    (y : H) : ∑ i, ‖A i y‖^2 = ‖y‖^2 := by
  have he := congrArg (azQForm y) ha
  rw [map_sum] at he
  simp only [azQFormApply] at he
  exact he.trans (azDotSelf _)


theorem azPacketLower (d : StandardModular R x) : AzPacketLower d := by
  intro a p hp γ δ hγ hδ hδ'
  have hg := azNarrowRegular hδ
  have hV := azNarrowVolPos hδ
  obtain ⟨M,hM,hm⟩ := azHalfMass (azWindowVolInt hg) hV
  refine ⟨M,hM,?_⟩
  intro ι hι A B ha hb hj hu hv hc
  have he : 0 < γ/4 := by positivity
  obtain ⟨K,hK,s,Y,hY,hS,hC,hR,hE⟩ :=
    azPacketReady d (azSystemOfStandard d) le_rfl a p hp ha hb hj
      (azColumnUnit hu) (azColumnUnit hv) hδ hδ' he
  refine ⟨K × ι,inferInstance,s,Y,hY,hS,hC,hR,?_⟩
  have hl := (azPositiveSignal (azSystemOfStandard d) hg A a p hp hγ hV hm hc).trans hE
  linarith

end PureSW
end
