import SWStart.ModularFlow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

/-- Real spectral coordinate of the bounded modular contraction. -/
def azTheta (t : ℝ) : ℝ := (Real.log (1+t)-Real.log (1-t))/2

theorem azPhaseTheta (s t : ℝ) :
    azPhase s t = Complex.exp ((s:ℂ)*Complex.I*(azTheta t : ℂ)) := by
  rw [azPhase,azTheta,Complex.ofReal_div,Complex.ofReal_ofNat]
  congr 1
  ring

theorem azThetaCont {t : ℝ} (ht : |t| < 1) : ContinuousAt azTheta t := by
  have ht' := abs_lt.mp ht
  have hp : 1+t ≠ 0 := by linarith
  have hm : 1-t ≠ 0 := by linarith
  unfold azTheta
  fun_prop (disch := assumption)

theorem azThetaNeg (t : ℝ) : azTheta (-t) = -azTheta t := by
  simp only [azTheta,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem azThetaZero : azTheta 0 = 0 := by simp [azTheta]

theorem azThetaMargin {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ t : ℝ, |t| < 1 → |azTheta t| ≤ M → |t| ≤ ρ := by
  let K := Real.exp (2*M)
  have hk : 0 < K := Real.exp_pos _
  refine ⟨K/(1+K),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  have he (t : ℝ) (ht : |t| < 1) (hu : azTheta t ≤ M) : t ≤ K/(1+K) := by
    have hp : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
    have hm : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
    have h : (1+t)/(1-t) ≤ K := by
      rw [← Real.exp_log (div_pos hp hm),Real.log_div hp.ne' hm.ne']
      apply Real.exp_le_exp.mpr
      unfold azTheta at hu
      linarith
    rw [div_le_iff₀ hm] at h
    rw [le_div_iff₀ (by positivity : 0 < 1+K)]
    linarith
  intro t ht hu
  apply abs_le.mpr
  constructor
  · have h := he (-t) (by simpa using ht) (by rw [azThetaNeg]; linarith [(abs_le.mp hu).1])
    linarith
  · exact he t ht (abs_le.mp hu).2

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

/-- A continuous function of the real modular coordinate with compact support. -/
structure AzMask where
  f : ℝ → ℂ
  cont : Continuous f
  support : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, M < |t| → f t = 0

def azLiftFn (g : AzMask) (t : AzInterval) : ℂ :=
  if |t.val| < 1 then g.f (azTheta t.val) else 0

theorem azLiftMargin (g : AzMask) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t : AzInterval, ρ < |t.val| → azLiftFn g t = 0 := by
  obtain ⟨M,hM,hg⟩ := g.support
  obtain ⟨ρ,hρ,hρ',he⟩ := azThetaMargin hM
  refine ⟨ρ,hρ,hρ',?_⟩
  intro t ht
  unfold azLiftFn
  split
  · next h =>
      apply hg
      exact lt_of_not_ge fun hh => (he _ h hh).not_gt ht
  · rfl

def azLift (g : AzMask) : C(AzInterval,ℂ) :=
  ⟨azLiftFn g,by
    rw [continuous_iff_continuousAt]
    intro t
    have h : ContinuousAt (fun u : AzInterval => |u.val|) t := by fun_prop
    by_cases ht : |t.val| < 1
    · have h' : ContinuousAt (fun u : AzInterval => azTheta u.val) t :=
        (azThetaCont ht).comp (f := fun u : AzInterval => u.val) continuous_subtype_val.continuousAt
      apply (g.cont.continuousAt.comp (f := fun u : AzInterval => azTheta u.val) h').congr
      filter_upwards [h.eventually (gt_mem_nhds ht)] with u hu
      exact (if_pos hu).symm
    · obtain ⟨ρ,_,hρ,he⟩ := azLiftMargin g
      apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [h.eventually (lt_mem_nhds (hρ.trans_le (not_lt.mp ht)))] with u hu
      exact (he u hu).symm⟩

theorem azLiftApply (g : AzMask) (t : AzInterval) (ht : |t.val| < 1) :
    azLift g t = g.f (azTheta t.val) := if_pos ht

def AzBand (m : AzCalculus D F) (I : Set ℝ) (y : H) : Prop :=
  ∀ f : C(AzInterval,ℂ),
    (∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ I → f t = 0) → m.ev f y = 0

theorem azBandMono (m : AzCalculus D F) {I J : Set ℝ} {y : H}
    (hy : AzBand m I y) (he : I ⊆ J) : AzBand m J y :=
  fun f h => hy f (fun t ht hi => h t ht (he hi))

theorem azBandFix (m : AzCalculus D F) {I : Set ℝ} {y : H}
    (hy : AzBand m I y) {f : C(AzInterval,ℂ)}
    (h : ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ I → f t = 1) :
    m.ev f y = y := by
  have he := hy (f-1) (by
    intro t ht hi
    change f t - 1 = 0
    rw [h t ht hi,sub_self])
  rw [map_sub,map_one,sub_apply,one_apply_eq_self] at he
  exact sub_eq_zero.mp he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azSinc (a t : ℝ) : ℝ := (1 - Real.cos (a*t)) / t^2

theorem azSincMeas (a : ℝ) : Measurable (azSinc a) := by
  unfold azSinc
  fun_prop

theorem azSincNonneg (a t : ℝ) : 0 ≤ azSinc a t :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

theorem azSincBound (a t : ℝ) : ‖azSinc a t‖ ≤ 2*a^2 := by
  rw [Real.norm_of_nonneg (azSincNonneg _ _),azSinc]
  by_cases h : t = 0
  · rw [h]
    simp
    positivity
  rw [div_le_iff₀ (sq_pos_of_ne_zero h)]
  rw [mul_assoc,← mul_pow]
  by_cases hx : |a*t| ≤ 1
  · have hx' : ‖((a*t:ℝ):ℂ)*Complex.I‖ ≤ 1 := by simpa using hx
    have he := (Complex.abs_re_le_norm _).trans (Complex.norm_exp_sub_one_sub_id_le hx')
    rw [Complex.sub_re,Complex.sub_re,Complex.exp_ofReal_mul_I_re,
      Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,norm_mul,
      Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    linarith [(abs_le.mp he).1,sq_nonneg (a*t)]
  · have he : (1:ℝ)^2 ≤ (a*t)^2 := by
      rw [← sq_abs (a*t)]
      exact pow_le_pow_left₀ zero_le_one (le_of_not_ge hx) 2
    linarith [Real.neg_one_le_cos (a*t)]

theorem azSincDecay (a t b : ℝ) (hb : 0 < b) (ht : b ≤ |t|) :
    ‖azSinc a t‖ ≤ 2/b^2 := by
  rw [Real.norm_of_nonneg (azSincNonneg _ _),azSinc]
  have he := pow_le_pow_left₀ hb.le ht 2
  rw [sq_abs] at he
  exact (div_le_div_of_nonneg_right (show 1-Real.cos (a*t) ≤ 2 by linarith [Real.neg_one_le_cos (a*t)]) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) he)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSincIntegrable (a : ℝ) : Integrable (azSinc a) := by
  let u := fun n : ℕ => {x : ℝ | 2^n ≤ |x| ∧ |x| ≤ 2^(n+1)}
  have ht (n : ℕ) : u n ⊆ Icc (-(2:ℝ)^(n+1)) (2^(n+1)) :=
    fun _ hx => abs_le.mp hx.2
  have hb (s : Set ℝ) (h : volume s < ⊤) : IntegrableOn (azSinc a) s :=
    IntegrableOn.of_bound h (azSincMeas a).aestronglyMeasurable _
      (ae_of_all _ (azSincBound a))
  have hfin (n : ℕ) : volume (u n) < ⊤ :=
    lt_of_le_of_lt (measure_mono (ht n)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hsum : Summable (fun n => ∫ x in u n, ‖azSinc a x‖) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left 8)
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (hfin n)
      (C := 2 / ((2:ℝ)^n)^2) (fun x hx => ?_)).trans ?_
    · rw [norm_norm]
      exact azSincDecay a x _ (by positivity) hx.1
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

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azSincMass : ℝ := ∫ t, azSinc 1 t

theorem azSincScale (a : ℝ) : (∫ t, azSinc a t) = |a| * azSincMass := by
  by_cases ha : a = 0
  · simp [ha,azSinc]
  let f := fun t : ℝ => a*t
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measure.map f volume = ENNReal.ofReal |a⁻¹| • volume := by
    ext s hs
    rw [Measure.map_apply hf hs,Measure.smul_apply,smul_eq_mul]
    exact Real.volume_preimage_mul_left ha s
  have hi := integral_map (μ := volume) hf.aemeasurable
    (show AEStronglyMeasurable (azSinc 1) (Measure.map f volume) from
      (azSincMeas 1).aestronglyMeasurable)
  have he : azSinc a = fun t => a^2 * azSinc 1 (f t) := by
    funext t
    unfold azSinc f
    rw [one_mul,mul_pow,← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  rw [he,integral_const_mul,← hi,hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul,← mul_assoc,abs_inv,← sq_abs a]
  rw [sq,mul_assoc |a| |a| |a|⁻¹,mul_inv_cancel₀ (abs_ne_zero.mpr ha),mul_one]
  rfl

theorem azSincMassPos : 0 < azSincMass := by
  have ht : ContinuousAt (azSinc 1) Real.pi := by
    unfold azSinc
    fun_prop (disch := positivity)
  have hp : azSinc 1 Real.pi ≠ 0 := by
    unfold azSinc
    rw [one_mul,Real.cos_pi]
    positivity
  have hm : Real.pi ∈ interior (Function.support (azSinc 1)) := by
    rw [mem_interior_iff_mem_nhds]
    exact ht.eventually (isOpen_ne.mem_nhds hp)
  apply (integral_pos_iff_support_of_nonneg (fun t => azSincNonneg 1 t) (azSincIntegrable 1)).mpr
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨_,hm⟩) (measure_mono interior_subset)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSincCos (a u : ℝ) :
    (∫ t, azSinc a t * Real.cos (u*t)) =
      ((|u+a| + |u-a|)/2 - |u|) * azSincMass := by
  have he : (fun t => azSinc a t * Real.cos (u*t)) =
      fun t => (1/2:ℝ) * (azSinc (u+a) t + azSinc (u-a) t) - azSinc u t := by
    funext t
    unfold azSinc
    rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub]
    ring
  have hi : Integrable (fun t => (1/2:ℝ)*(azSinc (u+a) t + azSinc (u-a) t)) :=
    ((azSincIntegrable (u+a)).add (azSincIntegrable (u-a))).const_mul _
  rw [he,integral_sub hi
    (azSincIntegrable u),integral_const_mul,integral_add (azSincIntegrable (u+a))
      (azSincIntegrable (u-a)),azSincScale,azSincScale,azSincScale]
  ring

def azChar (u t : ℝ) := Complex.exp (((u*t:ℝ):ℂ) * Complex.I)

theorem azCharNorm (u t : ℝ) : ‖azChar u t‖ = 1 := by
  simp [azChar,Complex.norm_exp]

theorem azCharStar (u t : ℝ) : star (azChar u t) = azChar u (-t) := by
  simp [azChar,← Complex.exp_conj]

theorem azCharAdd (u v t : ℝ) : azChar u t * azChar v t = azChar (u+v) t := by
  rw [azChar,azChar,azChar,← Complex.exp_add,add_mul,Complex.ofReal_add,add_mul]

theorem azCharPhase (u t : ℝ) : azChar (azTheta u) t = azPhase t u := by
  rw [azPhaseTheta,azChar,Complex.ofReal_mul]
  congr 1
  ring

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azCharCont (u : ℝ) : Continuous (azChar u) := by unfold azChar; fun_prop

theorem azCharIntegrable {g : ℝ → ℂ} (hg : Integrable g) (u : ℝ) :
    Integrable (fun t => g t * azChar u t) := by
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul (azCharCont u).aestronglyMeasurable)
  apply ae_of_all
  intro t
  rw [Pi.mul_apply,norm_mul,azCharNorm,mul_one]

theorem azSincValue (a u : ℝ) :
    (∫ t, (azSinc a t:ℂ) * azChar u t) =
      (((|u+a| + |u-a|)/2 - |u|) * azSincMass : ℝ) := by
  let g := fun t => (azSinc a t:ℂ) * azChar u t
  have hg : Integrable g := azCharIntegrable (azSincIntegrable a).ofReal u
  have he (t : ℝ) : g (-t) = star (g t) := by
    unfold g
    rw [star_mul,mul_comm (star (azChar u t)),azCharStar]
    have h : azSinc a (-t) = azSinc a t := by simp [azSinc]
    rw [h,Complex.star_def,Complex.conj_ofReal]
  have hneg : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    simpa using Real.volume_preimage_mul_left (a := -1) (by norm_num) s
  have hs : star (∫ t, g t) = ∫ t, g t := by
    have h := integral_map (μ := (volume : Measure ℝ)) (f := g)
      (measurable_neg.aemeasurable) (by rw [hneg]; exact hg.aestronglyMeasurable)
    rw [hneg] at h
    rw [Complex.star_def,← integral_conj]
    exact (integral_congr_ae (ae_of_all _ (fun t => (he t).symm))).trans h.symm
  change (∫ t, g t) = _
  apply Complex.ext
  · rw [Complex.ofReal_re,← azSincCos,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hg]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change ((azSinc a t:ℂ) * Complex.exp (((u*t:ℝ):ℂ) * Complex.I)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
  · have h := congrArg Complex.im hs
    rw [Complex.star_def,Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

structure AzTransfer extends AzMask where
  w : ℝ → ℂ
  int : Integrable w
  transform : ∀ u : ℝ, (∫ t, w t * azChar u t) = f u

def azTent (a u : ℝ) := max (a-|u|) 0

theorem azTentValue {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    (|u+a| + |u-a|)/2 - |u| = azTent a u := by
  unfold azTent
  rcases le_total u (-a) with h | h
  · rw [abs_of_nonpos (show u+a ≤ 0 by linarith),
      abs_of_nonpos (show u-a ≤ 0 by linarith),abs_of_nonpos (show u ≤ 0 by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_total u a with h' | h'
  · rw [abs_of_nonneg (show 0 ≤ u+a by linarith),
      abs_of_nonpos (show u-a ≤ 0 by linarith),
      max_eq_left (sub_nonneg.mpr (abs_le.mpr ⟨h,h'⟩))]
    ring
  · rw [abs_of_nonneg (show 0 ≤ u+a by linarith),
      abs_of_nonneg (show 0 ≤ u-a by linarith),abs_of_nonneg (show 0 ≤ u by linarith),
      max_eq_right (by linarith)]
    ring

def azWindow (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : AzTransfer where
  f u := (((azTent b u-azTent a u)/(b-a):ℝ):ℂ)
  cont := by unfold azTent; fun_prop (disch := linarith)
  support := by
    refine ⟨b,ha.trans hab.le,?_⟩
    intro u hu
    simp [azTent,max_eq_right (show b-|u| ≤ 0 by linarith),
      max_eq_right (show a-|u| ≤ 0 by linarith)]
  w t := (((b-a)*azSincMass:ℝ):ℂ)⁻¹ * ((azSinc b t:ℂ)-(azSinc a t:ℂ))
  int := (((azSincIntegrable b).ofReal (𝕜 := ℂ)).sub
    ((azSincIntegrable a).ofReal (𝕜 := ℂ))).const_mul _
  transform u := by
    simp only [mul_assoc,sub_mul]
    have h₁ : Integrable (fun t => (azSinc b t:ℂ)*azChar u t) := azCharIntegrable ((azSincIntegrable b).ofReal (𝕜 := ℂ)) u
    have h₂ : Integrable (fun t => (azSinc a t:ℂ)*azChar u t) := azCharIntegrable ((azSincIntegrable a).ofReal (𝕜 := ℂ)) u
    rw [integral_const_mul,integral_sub h₁ h₂,azSincValue,azSincValue,
      azTentValue (ha.trans hab.le),azTentValue ha,
      ← Complex.ofReal_sub,← Complex.ofReal_inv,← Complex.ofReal_mul]
    have ht := azSincMassPos
    congr 1
    field_simp

def azTranslate (g : AzTransfer) (s : ℝ) : AzTransfer where
  f u := g.f (u-s)
  cont := g.cont.comp (continuous_id.sub continuous_const)
  support := by
    obtain ⟨M,hM,hg⟩ := g.support
    refine ⟨M+|s|,by positivity,?_⟩
    intro u hu
    apply hg
    have h := abs_add_le (u-s) s
    rw [sub_add_cancel] at h
    linarith
  w t := g.w t * azChar (-s) t
  int := azCharIntegrable g.int (-s)
  transform u := by
    simp only [mul_assoc,azCharAdd,neg_add_eq_sub]
    exact g.transform _

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azWindowOne {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : ℝ} (hu : |u| ≤ a) :
    (azWindow a b ha hab).f u = 1 := by
  change ((((azTent b u-azTent a u)/(b-a)):ℝ):ℂ) = 1
  rw [azTent,azTent,max_eq_left (sub_nonneg.mpr (hu.trans hab.le)),
    max_eq_left (sub_nonneg.mpr hu),sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr hab.ne'),
    Complex.ofReal_one]

theorem azWindowZero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : ℝ} (hu : b ≤ |u|) :
    (azWindow a b ha hab).f u = 0 := by
  change ((((azTent b u-azTent a u)/(b-a)):ℝ):ℂ) = 0
  simp [azTent,max_eq_right (sub_nonpos.mpr hu),max_eq_right (sub_nonpos.mpr (hab.le.trans hu))]

theorem azTranslateValue (g : AzTransfer) (s u : ℝ) :
    (azTranslate g s).f u = g.f (u-s) := rfl

theorem azTranslateNorm (g : AzTransfer) (s : ℝ) :
    (∫ t, ‖(azTranslate g s).w t‖) = ∫ t, ‖g.w t‖ := by
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change ‖g.w t * azChar (-s) t‖ = _
  rw [norm_mul,azCharNorm,mul_one]

theorem azWindowNorm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∫ t, ‖(azWindow a b ha hab).w t‖) ≤ (b+a)/(b-a) := by
  let L := ((b-a)*azSincMass)⁻¹
  have hl := azSincMassPos
  have hb := ha.trans hab.le
  have he (t : ℝ) : ‖(azWindow a b ha hab).w t‖ ≤ L * (azSinc b t + azSinc a t) := by
    change ‖(((b-a)*azSincMass:ℝ):ℂ)⁻¹ * ((azSinc b t:ℂ)-(azSinc a t:ℂ))‖ ≤ _
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg
      (mul_nonneg (sub_nonneg.mpr hab.le) hl.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hab.le) hl.le))
    simpa only [Complex.norm_real,Real.norm_of_nonneg (azSincNonneg _ _)] using
      norm_sub_le (azSinc b t:ℂ) (azSinc a t:ℂ)
  have hint : Integrable (fun t => L * (azSinc b t + azSinc a t)) :=
    ((azSincIntegrable b).add (azSincIntegrable a)).const_mul L
  apply (integral_mono (azWindow a b ha hab).int.norm hint he).trans
  rw [integral_const_mul,integral_add (azSincIntegrable b) (azSincIntegrable a),azSincScale,
    azSincScale,abs_of_nonneg hb,abs_of_nonneg ha]
  unfold L
  exact le_of_eq (by field_simp)

end PureSW
end
