import SWStart.Companion

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azShift (s : ℝ) : ℝ ≃ᵐ ℝ where
  toFun t := t-s
  invFun t := t+s
  left_inv t := sub_add_cancel t s
  right_inv t := add_sub_cancel_right t s
  measurable_toFun := measurable_id.sub measurable_const
  measurable_invFun := measurable_id.add measurable_const

theorem azShiftPreserves (s : ℝ) : MeasurePreserving (azShift s) volume volume := by
  refine ⟨(azShift s).measurable,?_⟩
  symm
  apply Measure.ext_of_Ioc
  intro a b _
  have he : (azShift s) ⁻¹' Ioc a b = Ioc (a+s) (b+s) := by
    ext t
    change a < t-s ∧ t-s ≤ b ↔ a+s < t ∧ t ≤ b+s
    rw [lt_sub_iff_add_lt,sub_le_iff_le_add]
  rw [Measure.map_apply (azShift s).measurable measurableSet_Ioc,he,
    Real.volume_Ioc,Real.volume_Ioc,add_sub_add_right_eq_sub]

theorem azShiftIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (f : ℝ → E) : (∫ t, f (t-s)) = ∫ t, f t :=
  (azShiftPreserves s).integral_comp (azShift s).measurableEmbedding f

theorem azShiftInt {E : Type*} [NormedAddCommGroup E] (s : ℝ)
    {f : ℝ → E} (h : Integrable f) : Integrable (fun t => f (t-s)) :=
  (azShiftPreserves s).integrable_comp_of_integrable h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azTail (t : ℝ) := 1/(1+t^2)

theorem azTailNonneg (t : ℝ) : 0 ≤ azTail t := by unfold azTail; positivity

theorem azTailBound (t : ℝ) : ‖azTail t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (azTailNonneg _),azTail]
  exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))

theorem azTailDecay (t b : ℝ) (hb : 0 < b) (ht : b ≤ |t|) :
    ‖azTail t‖ ≤ 2/b^2 := by
  rw [Real.norm_of_nonneg (azTailNonneg _),azTail]
  have hh := pow_le_pow_left₀ hb.le ht 2
  rw [sq_abs] at hh
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (show b^2 ≤ 1+t^2 by linarith)).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem azTailMeas : Measurable azTail := by unfold azTail; fun_prop

theorem azTailIntegrable : Integrable azTail := by
  let u := fun n : ℕ => {x : ℝ | 2^n ≤ |x| ∧ |x| ≤ 2^(n+1)}
  have ht (n : ℕ) : u n ⊆ Icc (-(2:ℝ)^(n+1)) (2^(n+1)) :=
    fun _ hx => abs_le.mp hx.2
  have hb (s : Set ℝ) (h : volume s < ⊤) : IntegrableOn azTail s :=
    IntegrableOn.of_bound h azTailMeas.aestronglyMeasurable _
      (ae_of_all _ azTailBound)
  have hfin (n : ℕ) : volume (u n) < ⊤ :=
    lt_of_le_of_lt (measure_mono (ht n)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hsum : Summable (fun n => ∫ x in u n, ‖azTail x‖) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left 8)
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (hfin n)
      (C := 2 / ((2:ℝ)^n)^2) (fun x hx => ?_)).trans ?_
    · rw [norm_norm]
      exact azTailDecay x _ (by positivity) hx.1
    · refine (mul_le_mul_of_nonneg_left (measureReal_mono (ht n) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (by positivity)).trans ?_
      rw [Real.volume_real_Icc,sub_neg_eq_add,max_eq_left (by positivity),pow_succ,one_div,inv_pow]
      field_simp
      exact le_of_eq (by ring)
  have hs := integrableOn_iUnion_of_summable_integral_norm (fun n => hb _ (hfin n)) hsum
  have he : Icc (-1:ℝ) 1 ∪ (⋃ n, u n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : |x| ≤ 1
    · exact Or.inl (abs_le.mp hx)
    · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (le_of_not_ge hx) (by norm_num : (1:ℝ)<2)
      exact Or.inr (Set.mem_iUnion.mpr ⟨n,hn,hn'.le⟩)
  have hh := (hb (Icc (-1) 1) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).union hs
  rwa [he,integrableOn_univ] at hh

open MeasureTheory

def azPulse (t : ℝ) := azSinc 2 t - azSinc 1 t

theorem azPulseBound (t : ℝ) : |azPulse t| ≤ 10 := by
  have h₂ := azSincBound 2 t
  have h₁ := azSincBound 1 t
  rw [Real.norm_eq_abs] at h₂ h₁
  rw [azPulse,abs_le]
  constructor <;> linarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₁).1,(abs_le.mp h₁).2]

theorem azPulseEq (t : ℝ) : t^2 * azPulse t = Real.cos t - Real.cos (2*t) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [azPulse,azSinc,azSinc,one_mul]
  field_simp
  ring

theorem azPulseDecay (t : ℝ) : t^2 * |azPulse t| ≤ 2 := by
  rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,azPulseEq]
  rw [abs_le]
  constructor <;> linarith [Real.cos_le_one t,Real.neg_one_le_cos t,
    Real.cos_le_one (2*t),Real.neg_one_le_cos (2*t)]

def azPulseMajor (M : ℝ) (t : ℝ) := (14+20*M^2) * azTail t

theorem azPulseMajorInt (M : ℝ) : Integrable (azPulseMajor M) :=
  azTailIntegrable.const_mul _

theorem azPulseMajorBound {M s : ℝ} (hs : |s| ≤ M) (t : ℝ) :
    |azPulse (t-s)| ≤ azPulseMajor M t := by
  rw [azPulseMajor,azTail,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at he
  have hsq : 1+t^2 ≤ 1+2*M^2+2*(t-s)^2 := by nlinarith [sq_nonneg (t-2*s)]
  refine (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans ?_
  have hb := mul_le_mul_of_nonneg_right (azPulseBound (t-s))
    (show 0 ≤ 1+2*M^2 by positivity)
  linarith [azPulseDecay (t-s)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem azCosDiff (u v : ℝ) : |Real.cos u - Real.cos v| ≤ 2 * |u-v| := by
  have hc : ‖azChar u (-1) - azChar (-v) 1‖ ≤ 2 * |u-v| := by
    have ht := azCharDiff (δ := |u-v|/2) (β := v) (u := u) (by linarith) 1
    unfold azOsc at ht
    exact ht.trans ((min_le_right _ _).trans (by rw [abs_one]; linarith [abs_nonneg (u-v)]))
  have hr := (Complex.abs_re_le_norm _).trans hc
  simpa only [Complex.sub_re,azChar,Complex.exp_ofReal_mul_I_re,mul_neg,mul_one,Real.cos_neg] using hr

theorem azPulseDiffAux {s t : ℝ} :
    t^2 * |azPulse (t-s) - azPulse t| ≤ |s| * (10 * (2*|t|+|s|) + 6) := by
  have he : t^2 * (azPulse (t-s) - azPulse t) =
      (s * (2*t-s)) * azPulse (t-s) + (Real.cos (t-s)-Real.cos t)
       - (Real.cos (2*(t-s))-Real.cos (2*t)) := by
    linarith [azPulseEq (t-s),azPulseEq t]
  rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,he]
  have h₁ : |Real.cos (t-s)-Real.cos t| ≤ 2 * |s| := by
    simpa using azCosDiff (t-s) t
  have h₂ : |Real.cos (2*(t-s))-Real.cos (2*t)| ≤ 4 * |s| := by
    refine (azCosDiff _ _).trans_eq ?_
    rw [show 2*(t-s)-2*t = -(2*s) by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have h₃ : |(s * (2*t-s)) * azPulse (t-s)| ≤ |s| * (2*|t|+|s|) * 10 := by
    rw [abs_mul,abs_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (azPulseBound _)
      (abs_nonneg _) (by positivity)
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azPulseError (M δ t : ℝ) :=
  if t = 0 then 2 * azPulseMajor M t
  else min (2 * azPulseMajor M t) ((δ*M) * (10 * (2*|t|+M) + 6) / t^2)

theorem azPulseErrorDom {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (t : ℝ) :
    ‖azPulseError M δ t‖ ≤ 2 * azPulseMajor M t := by
  have h : 0 ≤ azPulseMajor M t := by unfold azPulseMajor azTail; positivity
  rw [azPulseError]
  split
  · rw [Real.norm_of_nonneg (by positivity)]
  · rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _

theorem azPulseErrorMeas (M δ : ℝ) : Measurable (azPulseError M δ) := by
  apply Measurable.ite (measurableSet_singleton (0:ℝ))
  · unfold azPulseMajor azTail
    fun_prop
  · unfold azPulseMajor azTail
    fun_prop

theorem azPulseErrorInt {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    Integrable (azPulseError M δ) :=
  ((azPulseMajorInt M).const_mul 2).mono' (azPulseErrorMeas _ _).aestronglyMeasurable
    (ae_of_all _ (azPulseErrorDom hM hδ))

theorem azPulseErrorBound {M δ s : ℝ} (hM : 0 ≤ M) (hδ : δ ≤ 1) (hs : |s| ≤ δ*M) (t : ℝ) :
    |azPulse (t-s) - azPulse t| ≤ azPulseError M δ t := by
  have hs' := hs.trans (mul_le_of_le_one_left hM hδ)
  have h₁ : |azPulse (t-s) - azPulse t| ≤ 2 * azPulseMajor M t := by
    rw [sub_eq_add_neg (azPulse _)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,two_mul]
    exact add_le_add (azPulseMajorBound hs' t)
      (by simpa only [sub_zero] using azPulseMajorBound (s := 0) (by rwa [abs_zero] : |(0:ℝ)| ≤ M) t)
  rw [azPulseError]
  split
  · exact h₁
  · next ht =>
    apply le_min h₁
    rw [le_div_iff₀ (sq_pos_of_ne_zero ht),mul_comm]
    refine azPulseDiffAux.trans ?_
    exact mul_le_mul hs (by linarith) (by positivity) ((abs_nonneg _).trans hs)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPulseErrorLim {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun δ => ∫ t, azPulseError M δ t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz : (∫ _t : ℝ, (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * azPulseMajor M t)
    (F := fun δ => azPulseError M δ) _ _ ((azPulseMajorInt _).const_mul 2)
  · have hn : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with t ht
    have hc : Continuous (fun δ => min (2 * azPulseMajor M t)
        ((δ*M) * (10 * (2*|t|+M) + 6) / t^2)) := by fun_prop (disch := positivity)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hm : 0 ≤ azPulseMajor M t := by unfold azPulseMajor azTail; positivity
    simpa only [azPulseError,if_neg ht,zero_mul,zero_div,min_eq_right (by positivity :
      0 ≤ 2 * azPulseMajor M t)] using h
  · exact Eventually.of_forall fun δ => (azPulseErrorMeas _ _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ae_of_all _ (azPulseErrorDom hM (le_of_lt hδ))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azRescaleMap {δ : ℝ} (hδ : 0 < δ) :
    Measure.map (fun t => δ*t) volume = ENNReal.ofReal (δ⁻¹) • (volume : Measure ℝ) := by
  have hf : Measurable (fun t => δ*t) := by fun_prop
  ext s hs
  rw [Measure.map_apply hf hs,Measure.smul_apply,smul_eq_mul,
    Real.volume_preimage_mul_left hδ.ne',abs_of_pos (inv_pos.mpr hδ)]

def azRescale (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) := (δ / azSincMass) * f (δ*t)

theorem azRescaleInt {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f) : Integrable (azRescale δ f) := by
  have hm : Measurable (fun t => δ*t) := by fun_prop
  have hk : Integrable f (Measure.map (fun t => δ*t) volume) := by
    rw [azRescaleMap hδ]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have hz := hk.comp_measurable hm
  exact hz.const_mul (δ / azSincMass)

theorem azRescaleIntegral {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, azRescale δ f t) = (∫ t, f t) / azSincMass := by
  have hm : Measurable (fun t => δ*t) := by fun_prop
  have he := integral_map (μ := volume) (f := f) hm.aemeasurable hf.aestronglyMeasurable
  rw [azRescaleMap hδ,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at he
  unfold azRescale
  rw [integral_const_mul,← he]
  have hC := azSincMassPos
  field_simp

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSincRescale {δ : ℝ} (hδ : 0 < δ) (a t : ℝ) :
    azSinc (a*δ) t = δ^2 * azSinc a (δ*t) := by
  rw [azSinc,azSinc,mul_assoc,mul_pow,← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hδ.ne')]

theorem azPulseScale {δ : ℝ} (hδ : 0 < δ) (p t : ℝ) :
    (azFlat p δ (2*δ) hδ.le (by linarith)).w t =
      ((azRescale δ azPulse t:ℝ):ℂ) * azChar (-p) t := by
  change ((((2*δ-δ)*azSincMass:ℝ):ℂ)⁻¹ * ((azSinc (2*δ) t:ℂ)-(azSinc δ t:ℂ))) * _ = _
  congr 1
  rw [azSincRescale hδ,show azSinc δ t = δ^2 * azSinc 1 (δ*t)
      by simpa only [one_mul] using azSincRescale hδ 1 t,← Complex.ofReal_sub,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,azRescale,azPulse,show 2*δ-δ=δ by ring]
  have hC := azSincMassPos
  congr 1
  field_simp

theorem azCharShift (p t s : ℝ) :
    azChar (-p) (t-s) = azChar p s * azChar (-p) t := by
  rw [azChar,azChar,azChar,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  congr 3
  ring

theorem azPulseScaleNorm {δ : ℝ} (hδ : 0 < δ) (p t : ℝ) :
    ‖(azFlat p δ (2*δ) hδ.le (by linarith)).w t‖ =
      (δ / azSincMass) * |azPulse (δ*t)| := by
  rw [azPulseScale hδ,norm_mul,azCharNorm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,azRescale,abs_mul,
    abs_of_pos (div_pos hδ azSincMassPos)]

theorem azPulseScaleDiff {δ : ℝ} (hδ : 0 < δ) (p t s : ℝ) :
    ‖(azFlat p δ (2*δ) hδ.le (by linarith)).w (t-s) -
        azChar p s * (azFlat p δ (2*δ) hδ.le (by linarith)).w t‖ =
      (δ / azSincMass) * |azPulse (δ*t-δ*s) - azPulse (δ*t)| := by
  rw [azPulseScale hδ,azPulseScale hδ,azCharShift,mul_left_comm (azChar p s),
    ← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,azCharNorm,azCharNorm,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs,azRescale,azRescale,← mul_sub,mul_sub δ t s,abs_mul,
    abs_of_pos (div_pos hδ azSincMassPos)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azEnvelope (M δ : ℝ) := azRescale δ (azPulseMajor M)
def azEnvelopeErr (M δ : ℝ) := azRescale δ (azPulseError M δ)
def azEnvelopeMass (M : ℝ) := (∫ t, azPulseMajor M t) / azSincMass

theorem azPulseMajorMeas (M : ℝ) : Measurable (azPulseMajor M) :=
  measurable_const.mul azTailMeas

theorem azEnvelopeInt (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : Integrable (azEnvelope M δ) :=
  azRescaleInt hδ (azPulseMajorMeas _) (azPulseMajorInt _)

theorem azEnvelopeVal (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t, azEnvelope M δ t) = azEnvelopeMass M :=
  azRescaleIntegral hδ (azPulseMajorMeas M)

theorem azEnvelopeErrInt {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    Integrable (azEnvelopeErr M δ) :=
  azRescaleInt hδ (azPulseErrorMeas _ _) (azPulseErrorInt hM hδ.le)

theorem azEnvelopeErrLim {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun δ => ∫ t, azEnvelopeErr M δ t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (azPulseErrorLim hM).div_const azSincMass
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (azRescaleIntegral (show 0 < δ from hδ) (azPulseErrorMeas M δ)).symm

theorem azEnvelopeBound {M δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : |s| ≤ M) (p t : ℝ) :
    ‖(azFlat p δ (2*δ) hδ.le (by linarith)).w (t-s)‖ ≤ azEnvelope M δ t := by
  have hn : |δ*s| ≤ M := by
    rw [abs_mul,abs_of_pos hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ').trans hs
  rw [azPulseScaleNorm hδ,mul_sub]
  exact mul_le_mul_of_nonneg_left (azPulseMajorBound hn (δ*t)) (div_pos hδ azSincMassPos).le

theorem azEnvelopeErrBound {M δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : |s| ≤ M) (p t : ℝ) :
    ‖(azFlat p δ (2*δ) hδ.le (by linarith)).w (t-s) -
      azChar p s * (azFlat p δ (2*δ) hδ.le (by linarith)).w t‖ ≤ azEnvelopeErr M δ t := by
  have hn : |δ*s| ≤ δ*M := by
    rw [abs_mul,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left hs hδ.le
  rw [azPulseScaleDiff hδ]
  exact mul_le_mul_of_nonneg_left (azPulseErrorBound ((abs_nonneg _).trans hs) hδ' hn (δ*t))
    (div_pos hδ azSincMassPos).le

end PureSW
end
