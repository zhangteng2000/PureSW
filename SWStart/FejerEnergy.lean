import SWStart.FejerKernel

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azDotCont : Continuous (fun p : H × H => azDot p.1 p.2) := by
  simp only [azDotApply]
  fun_prop

def azCorrel (f : ℝ → H) (r t s : ℝ) :=
  azDot (f t) (((azFejer r s:ℂ) * azChar t s) • azHFT f s)

theorem azCorrelInt {f : ℝ → H} (h : Integrable f) (r : ℝ) :
    Integrable (Function.uncurry (azCorrel f r)) (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × ℝ => azChar z.1 z.2) := by unfold azChar; fun_prop
  have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1) (volume.prod volume) :=
    h.aestronglyMeasurable.comp_fst
  have hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ => (azFejer r z.2:ℂ)) (volume.prod volume) :=
    ((azFejerInt r).ofReal (𝕜 := ℂ)).aestronglyMeasurable.comp_snd
  have hm3 : AEStronglyMeasurable (fun z : ℝ × ℝ => azHFT f z.2) (volume.prod volume) :=
    (azHFTCont h).aestronglyMeasurable.comp_snd
  have hm4 : AEStronglyMeasurable (fun z : ℝ × ℝ =>
      ((azFejer r z.2:ℂ) * azChar z.1 z.2) • azHFT f z.2) (volume.prod volume) :=
    (hm2.mul hc.aestronglyMeasurable).smul hm3
  have hm : AEStronglyMeasurable (Function.uncurry (azCorrel f r)) (volume.prod volume) := by
    have hm5 := azDotCont.comp_aestronglyMeasurable (hm1.prodMk hm4)
    exact hm5
  refine (h.norm.mul_prod ((azFejerInt r).norm.mul_const (∫ v, ‖f v‖))).mono' hm
    (ae_of_all _ fun z => ?_)
  change ‖azDot (f z.1) (((azFejer r z.2:ℂ) * azChar z.1 z.2) • azHFT f z.2)‖ ≤ _
  refine (azDotBound _ _).trans ?_
  rw [norm_smul,norm_mul,azCharNorm,mul_one,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (azHFTBound _ _) (norm_nonneg _)) (norm_nonneg _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azCorrelLeft {f : ℝ → H} (h : Integrable f) (r s : ℝ) :
    (∫ t, azCorrel f r t s) = azFejer r s * ‖azHFT f s‖^2 := by
  simp only [azCorrel,azDotChar]
  rw [integral_const_mul,(azDot (azHFT f s)).integral_comp_comm (azHFTInt h s)]
  exact congrArg (azFejer r s * ·) (azDotSelf _)

theorem azCorrelRight {f : ℝ → H} (h : Integrable f) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s, azCorrel f r t s) = azDot (f t) (∫ v, (azTri r (t-v):ℂ) • f v) := by
  have hi : Integrable (fun s => ((azFejer r s:ℂ) * azChar t s) • azHFT f s) :=
    (azCharIntegrable ((azFejerInt r).ofReal (𝕜 := ℂ)) t).smul_bdd
      (∫ v, ‖f v‖) (azHFTCont h).aestronglyMeasurable
      (ae_of_all _ (fun s => azHFTBound _ _))
  exact ((azDot (f t)).integral_comp_comm hi).trans (congrArg _ (azFejerInversion h hr t))

theorem azEnergyEq {f : ℝ → H} (h : Integrable f) (r : ℝ) :
    (∫ s, azFejer r s * ‖azHFT f s‖^2) = ∫ t, ∫ s, azCorrel f r t s := by
  simp only [← azCorrelLeft h r]
  exact (integral_integral_swap (azCorrelInt h r)).symm

theorem azEnergyInt {f : ℝ → H} (h : Integrable f) (r : ℝ) :
    Integrable (fun s => azFejer r s * ‖azHFT f s‖^2) := by
  simp only [← azCorrelLeft h r]
  exact (azCorrelInt h r).integral_prod_right

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azTriProduct {w : ℝ → ℝ} (hw : Integrable w) {r : ℝ} (hr : 0 < r) :
    Integrable (Function.uncurry (fun t v : ℝ => azTri r (t-v) * w v)) (volume.prod volume) := by
  have hm : Continuous (fun z : ℝ × ℝ => azTri r (z.1-z.2)) :=
    (azTriCont _).comp (continuous_fst.sub continuous_snd)
  apply (integrable_prod_iff' (hm.aestronglyMeasurable.mul
    hw.aestronglyMeasurable.comp_snd)).mpr
  constructor
  · apply ae_of_all
    intro v
    have he : (fun t => azTri r (t-v)) = fun t => azTri r (v-t) :=
      funext fun t => azTriSymm _ _ _
    have hi := azTriInt r v
    rw [← he] at hi
    exact hi.mul_const (w v)
  · have he (v : ℝ) : (∫ t, ‖azTri r (t-v) * w v‖) = ‖w v‖ := by
      simp only [norm_mul,Real.norm_of_nonneg (azTriNonneg hr _)]
      rw [integral_mul_const,show (fun t => azTri r (t-v)) = fun t => azTri r (v-t)
        from funext fun t => azTriSymm _ _ _,azTriMass hr,one_mul]
    change Integrable (fun v => ∫ t, ‖azTri r (t-v) * w v‖)
    simp only [he]
    exact hw.norm

theorem azTriConservation {w : ℝ → ℝ} (hw : Integrable w) {r : ℝ} (hr : 0 < r) :
    (∫ t, ∫ v, azTri r (t-v) * w v) = ∫ v, w v := by
  rw [integral_integral_swap (azTriProduct hw hr)]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  dsimp only
  rw [integral_mul_const,show (fun t => azTri r (t-v)) = fun t => azTri r (v-t)
    from funext fun t => azTriSymm _ _ _,azTriMass hr,one_mul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSquareInt {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B) :
    Integrable (fun t => ‖f t‖^2) := by
  simp only [pow_two]
  exact h.norm.mul_bdd h.norm.aestronglyMeasurable (c := B)
    (ae_of_all _ fun t => by simpa using hb t)

theorem azCorrelBound {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s, azCorrel f r t s) ≤ (1/2:ℝ) * (‖f t‖^2 + ∫ v, azTri r (t-v) * ‖f v‖^2) := by
  have hi : Integrable (fun v => (azTri r (t-v):ℂ) • f v) :=
    ((azTriInt r t).ofReal (𝕜 := ℂ)).smul_bdd B h.aestronglyMeasurable (ae_of_all _ hb)
  have hk : Integrable (fun v => azTri r (t-v) * ‖f v‖^2) :=
    (azTriInt r t).mul_bdd (azSquareInt h hb).aestronglyMeasurable (c := B^2)
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb v) 2)
  rw [azCorrelRight h hr,← (azDot (f t)).integral_comp_comm hi]
  calc
    _ ≤ ∫ v, (1/2:ℝ) * (azTri r (t-v) * ‖f t‖^2 + azTri r (t-v) * ‖f v‖^2) := by
       apply integral_mono ((azDot (f t)).integrable_comp hi)
         ((((azTriInt r t).mul_const _).add hk).const_mul _)
       intro v
       dsimp only [Pi.add_apply]
       rw [azDotReal]
       have he := azDotBound (f t) (f v)
       rw [Real.norm_eq_abs] at he
       have hg := (le_abs_self _).trans he
       have hi' : azDot (f t) (f v) ≤ (‖f t‖^2 + ‖f v‖^2)/2 := by
         nlinarith [sq_nonneg (‖f t‖ - ‖f v‖)]
       exact (mul_le_mul_of_nonneg_left hi' (azTriNonneg hr _)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul,integral_add ((azTriInt r t).mul_const _) hk,
        integral_mul_const,azTriMass hr,one_mul]

theorem azEnergyBound {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    (∫ s, azFejer r s * ‖azHFT f s‖^2) ≤ ∫ t, ‖f t‖^2 := by
  have hi := azSquareInt h hb
  have hk : Integrable (fun t => ∫ v, azTri r (t-v) * ‖f v‖^2) :=
    (azTriProduct hi hr).integral_prod_left
  rw [azEnergyEq h]
  refine (integral_mono (azCorrelInt h r).integral_prod_left
    ((hi.add hk).const_mul (1/2:ℝ)) (azCorrelBound h hb hr)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hk,azTriConservation hi hr]
  ring

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azTriLimit {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    {t : ℝ} (ht : ContinuousAt f t) :
    Tendsto (fun r => ∫ v, (azTri r (t-v):ℂ) • f v) (𝓝[>] (0:ℝ)) (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hv⟩ := Metric.continuousAt_iff.mp ht (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hδ)]
    with r hr hrδ
  change 0 < r at hr
  have hi : Integrable (fun v => (azTri r (t-v):ℂ)) := (azTriInt r t).ofReal (𝕜 := ℂ)
  have h1 : Integrable (fun v => (azTri r (t-v):ℂ) • f v) :=
    hi.smul_bdd B h.aestronglyMeasurable (ae_of_all _ hb)
  let L := ContinuousLinearMap.toSpanSingleton ℂ (f t)
  have h2 : Integrable (fun v => (azTri r (t-v):ℂ) • f t) := L.integrable_comp hi
  have hc : (∫ v, (azTri r (t-v):ℂ) • f t) = f t := by
    have he := L.integral_comp_comm hi
    rw [integral_complex_ofReal,azTriMass hr,Complex.ofReal_one] at he
    exact he.trans (one_smul ℂ (f t))
  calc
    _ = ‖∫ v, ((azTri r (t-v):ℂ) • f v - (azTri r (t-v):ℂ) • f t)‖ := by
      rw [dist_eq_norm,integral_sub h1 h2,hc]
    _ ≤ ∫ v, azTri r (t-v) * (ε/2) := by
      refine norm_integral_le_of_norm_le ((azTriInt r t).mul_const _) (ae_of_all _ fun v => ?_)
      rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
      by_cases hv' : r ≤ |t-v|
      · rw [azTriZero hv',zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (azTriNonneg hr _)
      rw [← dist_eq_norm]
      exact (hv (by rw [dist_comm,Real.dist_eq]; exact (not_le.mp hv').trans hrδ)).le
    _ < ε := by rw [integral_mul_const,azTriMass hr,one_mul]; linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azEnergyLimit {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    (hc : ∀ t, t ≠ 0 → ContinuousAt f t) :
    Tendsto (fun r => ∫ s, azFejer r s * ‖azHFT f s‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t, ‖f t‖^2)) := by
  simp only [azEnergyEq h]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖ * B)
    (F := fun r t => ∫ s, azCorrel f r t s) _ _ (h.norm.mul_const B)
  · have hn : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with t ht
    have hz := (azDot (f t)).continuous.continuousAt.tendsto.comp (azTriLimit h hb (hc t ht))
    rw [azDotSelf] at hz
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (azCorrelRight h hr t).symm
  · exact Eventually.of_forall fun r => (azCorrelInt h r).integral_prod_left.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    apply ae_of_all
    intro t
    rw [azCorrelRight h hr]
    refine (azDotBound _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_integral_le_of_norm_le ((azTriInt r t).mul_const B)
      (ae_of_all _ fun v => ?_)).trans_eq ?_
    · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
      exact mul_le_mul_of_nonneg_left (hb v) (azTriNonneg hr _)
    · rw [integral_mul_const,azTriMass hr,one_mul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azFejerNeg (r s : ℝ) : azFejer r (-s) = azFejer r s := by
  simp [azFejer,azSinc]

theorem azReverseInt {f : ℝ → ℝ} (h : Integrable f) :
    (∫ s, f (-s)) = ∫ s, f s := by
  have hneg : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    simpa using Real.volume_preimage_mul_left (a := -1) (by norm_num) s
  have hi := integral_map (μ := (volume : Measure ℝ)) (f := f)
    measurable_neg.aemeasurable (by rw [hneg]; exact h.aestronglyMeasurable)
  rw [hneg] at hi
  exact hi.symm

theorem azEnergyReverse {f : ℝ → H} (h : Integrable f) (r : ℝ) :
    (∫ s, azFejer r s * ‖azHFT f (-s)‖^2) = ∫ s, azFejer r s * ‖azHFT f s‖^2 := by
  simpa only [azFejerNeg] using azReverseInt (azEnergyInt h r)

end PureSW
end
