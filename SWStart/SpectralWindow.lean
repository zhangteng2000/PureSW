import SWStart.ScalarWindow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

open MeasureTheory

theorem azRootBound (t : AzInterval) : ‖azRoot t‖ ≤ 1 := by
  change ‖(Real.sqrt (1-t.val^2) : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

theorem azModWaveBound (s : ℝ) : ‖modCalc_wave s‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  change ‖azPhase s t.val * azRoot t‖ ≤ _
  rw [norm_mul,modCalc_phase_norm,one_mul]
  exact azRootBound t

theorem azModWaveIntegral (g : AzTransfer) :
    Integrable (fun s => g.w s • modCalc_wave s) :=
  g.int.smul_bdd 1 modCalc_wave_continuous.aestronglyMeasurable (ae_of_all _ azModWaveBound)

theorem azModWaveValue (g : AzTransfer) :
    (∫ s, g.w s • modCalc_wave s) = azLift g.toAzMask * azRoot := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.integral_apply (azModWaveIntegral g) t]
  change (∫ s, g.w s * (azPhase s t.val * azRoot t)) = azLift g.toAzMask t * azRoot t
  simp only [← mul_assoc,← azCharPhase,integral_mul_const,g.transform]
  by_cases ht : |t.val| < 1
  · rw [azLiftApply g.toAzMask t ht]
  · have he : azRoot t = 0 := by
      have hh := le_antisymm (abs_le.mpr t.property) (le_of_not_gt ht)
      change (Real.sqrt (1-t.val^2) : ℂ) = 0
      rw [← sq_abs,hh,one_pow,sub_self,Real.sqrt_zero,Complex.ofReal_zero]
    rw [he,mul_zero,mul_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

open MeasureTheory

structure AzFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : ℝ → H →L[ℂ] H
  cont : ∀ y, Continuous (fun t => T t y)
  bound : ℝ
  nonneg : 0 ≤ bound
  norm : ∀ t y, ‖T t y‖ ≤ bound * ‖y‖

theorem azAvgInt (g : AzTransfer) (a : AzFamily H) (x : H) :
    Integrable (fun t => g.w t • a.T t x) :=
  g.int.smul_bdd (a.bound * ‖x‖) (a.cont x).aestronglyMeasurable
    (ae_of_all _ (fun t => a.norm t x))

theorem azAvgNorm (g : AzTransfer) (a : AzFamily H) (x : H) :
    ‖∫ t, g.w t • a.T t x‖ ≤ ((∫ t, ‖g.w t‖) * a.bound) * ‖x‖ := by
  refine (norm_integral_le_of_norm_le (g.int.norm.mul_const (a.bound * ‖x‖))
    (ae_of_all _ (fun t => ?_))).trans_eq ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (a.norm t x) (norm_nonneg _)
  · rw [integral_mul_const,mul_assoc]

def azAvg (g : AzTransfer) (a : AzFamily H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∫ t, g.w t • a.T t x
       map_add' := by
         intro x y
         simp only [map_add,smul_add,integral_add (azAvgInt g a x) (azAvgInt g a y)]
       map_smul' := by
         intro c x
         simp only [map_smul,RingHom.id_apply,smul_comm _ c,integral_smul] } :
      H →ₗ[ℂ] H) ((∫ t, ‖g.w t‖) * a.bound) (azAvgNorm g a)

theorem azAvgApply (g : AzTransfer) (a : AzFamily H) (x : H) :
    azAvg g a x = ∫ t, g.w t • a.T t x := rfl

theorem azAvgBound (g : AzTransfer) (a : AzFamily H) :
    ‖azAvg g a‖ ≤ (∫ t, ‖g.w t‖) * a.bound :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (integral_nonneg (fun t => norm_nonneg _)) a.nonneg) (azAvgNorm g a)

def azUnitaryFamily (m : AzCalculus D F) (hf : DenseRange F) : AzFamily H where
  T := m.U
  cont := m.U_cont hf
  bound := 1
  nonneg := zero_le_one
  norm t y := by rw [unitary_preserves_norm (m.unitary t),one_mul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

open MeasureTheory

def azEv (m : AzCalculus D F) : C(AzInterval,ℂ) →L[ℂ] (H →L[ℂ] H) :=
  ⟨m.ev.toAlgHom.toLinearMap,m.ev_cont⟩

theorem azAvgUnitary (m : AzCalculus D F) (hf : DenseRange F) (g : AzTransfer) :
    azAvg g (azUnitaryFamily m hf) = m.ev (azLift g.toAzMask) := by
  apply ContinuousLinearMap.ext
  intro x
  apply hf.induction_on (p := fun x =>
    azAvg g (azUnitaryFamily m hf) x = m.ev (azLift g.toAzMask) x)
    x (isClosed_eq (azAvg g (azUnitaryFamily m hf)).continuous
      (m.ev (azLift g.toAzMask)).continuous)
  intro y
  let L := (ContinuousLinearMap.apply ℂ H y).comp (azEv m)
  have he := L.integral_comp_comm (azModWaveIntegral g)
  rw [azModWaveValue] at he
  change _ = m.ev (azLift g.toAzMask * azRoot) y at he
  rw [map_mul,m.root] at he
  rw [azAvgApply,← mul_apply_eq_comp]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change g.w s • m.U s (F y) = L (g.w s • modCalc_wave s)
  rw [map_smul]
  change g.w s • m.U s (F y) = g.w s • m.ev (modCalc_wave s) y
  rw [← mul_apply_eq_comp,m.UF]

theorem azAvgAction (m : AzCalculus D F) (hf : DenseRange F) (g : AzTransfer) (x : H) :
    (∫ t, g.w t • m.U t x) = m.ev (azLift g.toAzMask) x :=
  DFunLike.congr_fun (azAvgUnitary m hf g) x

theorem azMovingCont (m : AzCalculus D F) (hf : DenseRange F) {f : ℝ → H}
    (h : Continuous f) : Continuous (fun t => m.U t (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu := m.U_cont hf (f t)
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto t)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto t)
  have h3 := h1.add h2
  rw [zero_add] at h3
  apply squeeze_zero (fun _ => norm_nonneg _) _ h3
  intro u
  calc
    _ = ‖m.U u (f u - f t) + (m.U u (f t) - m.U t (f t))‖ := by
      rw [map_sub,sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ = _ := by rw [unitary_preserves_norm (m.unitary u)]

def azOrbit (m : AzCalculus D F) (hf : DenseRange F) (a : H →L[ℂ] H) : AzFamily H where
  T t := m.U t * a * m.U (-t)
  cont x := azMovingCont m hf (a.continuous.comp ((m.U_cont hf x).comp continuous_neg))
  bound := ‖a‖
  nonneg := norm_nonneg _
  norm t y := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,unitary_preserves_norm (m.unitary t)]
    exact (a.le_opNorm _).trans_eq (by rw [unitary_preserves_norm (m.unitary (-t))])

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

structure AzSystem (m : AzCalculus D F) (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Prop where
  dense : DenseRange F
  fixed : ∀ t, m.U t x = x
  stable : ∀ t : ℝ, ∀ a ∈ R, m.U t * a * star (m.U t) ∈ R
  sep : ∀ a ∈ R, a x = 0 → a = 0
  closed : ∀ a, (∀ b ∈ commutantAlgebra R, Commute b a) → a ∈ R

theorem azSystemOfCentralizer {S : Set (H →L[ℂ] H)} (hF : DenseRange F)
    (hx : ∀ t, m.U t x = x)
    (hs : ∀ t : ℝ, ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      m.U t * a * star (m.U t) ∈ StarSubalgebra.centralizer ℂ S)
    (he : ∀ a ∈ StarSubalgebra.centralizer ℂ S, a x = 0 → a = 0) :
    AzSystem m (StarSubalgebra.centralizer ℂ S) x := by
  refine ⟨hF,hx,hs,he,?_⟩
  intro a ha
  rw [StarSubalgebra.mem_centralizer_iff]
  intro b hb
  have h : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S) :=
    commutant_iff.mpr (fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hc b hb).1)
  exact ⟨(ha b h).eq,(ha (star b) (star_mem h)).eq⟩

theorem azMirrorPair (j : ModConj H) (a b : H →L[ℂ] H)
    (h : Commute (j.mirror b) a) : Commute (j.mirror a) b := by
  show j.mirror a * b = b * j.mirror a
  apply ContinuousLinearMap.ext
  intro y
  have he := congrArg j.J (DFunLike.congr_fun h.eq (j.J y))
  change j.J (j.J (b (j.J (a (j.J y))))) = j.J (a (j.J (b (j.J (j.J y))))) at he
  rw [j.invol,j.invol] at he
  exact he.symm

theorem azSystemOfStandard (d : StandardModular R x) : AzSystem d.m R x := by
  refine ⟨d.dense_F,d.U_fixed,d.stable,?_,?_⟩
  · intro a ha he
    have ht : star a = 0 := ContinuousLinearMap.ext (fun v => by
      apply d.codense.ext
      intro b hb
      change ⟪b x,star a v⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
        ← mul_apply_eq_comp,← (commutant_iff.mp hb a ha).eq,mul_apply_eq_comp,he,
        map_zero,inner_zero_left,inner_zero_right])
    exact star_eq_zero.mp ht
  · intro a ha
    have he : d.j.mirror a ∈ commutantAlgebra R := commutant_iff.mpr
      (fun b hb => azMirrorPair d.j a b (ha _ (d.mirror_left b hb)))
    have hn : d.j.mirror (d.j.mirror a) = a := by
      apply ContinuousLinearMap.ext
      intro v
      change d.j.J (d.j.J (a (d.j.J (d.j.J v)))) = _
      rw [d.j.invol,d.j.invol]
    exact hn ▸ d.mirror_right _ he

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

def azFilter (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  azAvg g (azOrbit m d.dense a)

theorem azFilterApply (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) (y : H) :
    azFilter d g a y = ∫ t, g.w t • m.U t (a (m.U (-t) y)) := rfl

theorem azFilterInt (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) (y : H) :
    Integrable (fun t => g.w t • m.U t (a (m.U (-t) y))) :=
  azAvgInt g (azOrbit m d.dense a) y

theorem azFilterNorm (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) :
    ‖azFilter d g a‖ ≤ (∫ t, ‖g.w t‖) * ‖a‖ :=
  azAvgBound g (azOrbit m d.dense a)

theorem azFilterMem (d : AzSystem m R x) (g : AzTransfer) {a : H →L[ℂ] H} (ha : a ∈ R) :
    azFilter d g a ∈ R := by
  apply d.closed
  intro b hb
  show b * azFilter d g a = azFilter d g a * b
  apply ContinuousLinearMap.ext
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,azFilterApply,azFilterApply,
    ← b.integral_comp_comm (azFilterInt d g a y)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have h := d.stable t a ha
  rw [m.star_U] at h
  have he := DFunLike.congr_fun (commutant_iff.mp hb _ h).eq y
  simp only [map_smul]
  exact congrArg (fun v : H => g.w t • v) he

theorem azFilterAt (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) :
    azFilter d g a x = m.ev (azLift g.toAzMask) (a x) := by
  rw [azFilterApply]
  simp only [d.fixed]
  exact azAvgAction m d.dense g (a x)

theorem azFilterBand (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H)
    {I : Set ℝ} (hi : ∀ t, t ∉ I → g.f t = 0) :
    AzBand m I (azFilter d g a x) := by
  intro f hf
  have he : f * azLift g.toAzMask = 0 := by
    apply ContinuousMap.ext
    intro t
    change f t * azLiftFn g.toAzMask t = 0
    rw [azLiftFn]
    split
    · next ht =>
      by_cases h : azTheta t.val ∈ I
      · rw [hf t ht h,zero_mul]
      · rw [hi _ h,mul_zero]
    · rw [mul_zero]
  rw [azFilterAt,← mul_apply_eq_comp,← map_mul,he,map_zero,zero_apply]

theorem azFilterFix (d : AzSystem m R x) (g : AzTransfer)
    {a : H →L[ℂ] H} (ha : a ∈ R) {I : Set ℝ} (h : AzBand m I (a x))
    (hi : ∀ t ∈ I, g.f t = 1) : azFilter d g a = a := by
  apply sub_eq_zero.mp
  apply d.sep _ (R.sub_mem (azFilterMem d g ha) ha)
  rw [sub_apply,azFilterAt,sub_eq_zero]
  exact azBandFix m h (fun t ht ht' => (azLiftApply _ t ht).trans (hi _ ht'))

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

def azConjTransfer (g : AzTransfer) : AzTransfer where
  f u := star (g.f (-u))
  cont := (g.cont.comp continuous_neg).star
  support := by
    obtain ⟨M,hM,hg⟩ := g.support
    exact ⟨M,hM,fun t ht => by rw [hg (-t) (by simpa using ht),star_zero]⟩
  w t := star (g.w t)
  int := Complex.conjCLE.toContinuousLinearMap.integrable_comp g.int
  transform u := by
    rw [← g.transform (-u),Complex.star_def,← integral_conj]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change star (g.w t) * azChar u t = star (g.w t * azChar (-u) t)
    rw [star_mul,azCharStar,mul_comm]
    simp [azChar]

theorem azFilterAdjoint (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) :
    star (azFilter d g a) = azFilter d (azConjTransfer g) (star a) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    azFilterApply,azFilterApply]
  rw [← inner_conj_symm,← innerSL_apply_apply ℂ y,
    ← (innerSL ℂ y).integral_comp_comm (azFilterInt d g a z),← integral_conj,
    ← innerSL_apply_apply ℂ z,← (innerSL ℂ z).integral_comp_comm
      (azFilterInt d (azConjTransfer g) (star a) y)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (starRingEnd ℂ) ⟪y,g.w t • (m.U t * a * m.U (-t)) z⟫_ℂ =
    ⟪z,star (g.w t) • (m.U t * star a * m.U (-t)) y⟫_ℂ
  rw [inner_conj_symm,inner_smul_left,inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,star_mul,star_mul,m.star_U,m.star_U,neg_neg,← mul_assoc]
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

def azFlat (c a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :=
  azTranslate (azWindow a b ha hab) c

theorem azFlatOne (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ) (hu : u ∈ Metric.closedBall c a) :
    (azFlat c a b ha hab).f u = 1 := by
  rw [Metric.mem_closedBall,Real.dist_eq] at hu
  exact azWindowOne ha hab hu

theorem azFlatZero (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ) (hu : u ∉ Metric.closedBall c b) :
    (azFlat c a b ha hab).f u = 0 := by
  rw [Metric.mem_closedBall,Real.dist_eq] at hu
  exact azWindowZero ha hab (not_le.mp hu).le

theorem azFlatBound (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ) : ‖(azFlat c a b ha hab).f u‖ ≤ 1 := by
  change ‖(((azTent b (u-c) - azTent a (u-c)) / (b-a) : ℝ):ℂ)‖ ≤ 1
  have hp : 0 < b-a := sub_pos.mpr hab
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor
  · apply le_trans (by norm_num : -(1:ℝ) ≤ 0)
    unfold azTent
    exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hp.le
  · rw [div_le_iff₀ hp,one_mul]
    unfold azTent
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith [le_max_left (a-|u-c|) 0]
    · linarith [le_max_right (a-|u-c|) 0]

theorem azBandFiltered (m : AzCalculus D F) (y : H)
    {c a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    AzBand m (Metric.closedBall c b)
      (m.ev (azLift (azFlat c a b ha hab).toAzMask) y) := by
  intro f hf
  have he : f * azLift (azFlat c a b ha hab).toAzMask = 0 := by
    apply ContinuousMap.ext
    intro t
    change f t * azLiftFn (azFlat c a b ha hab).toAzMask t = 0
    rw [azLiftFn]
    split
    · next ht =>
      by_cases h : azTheta t.val ∈ Metric.closedBall c b
      · rw [hf t ht h,zero_mul]
      · rw [azFlatZero c ha hab _ h,mul_zero]
    · rw [mul_zero]
  rw [← mul_apply_eq_comp,← map_mul,he,map_zero,zero_apply]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandNear {c a : ℝ} (ha : 0 ≤ a) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ Metric.closedBall c a → f t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : AzInterval, |t.val| < 1 →
      azTheta t.val ∈ Metric.closedBall c (a+δ) → ‖f t‖ ≤ ε := by
  obtain ⟨ρ,hρ,hρ',hh⟩ := azThetaMargin (show 0 ≤ a+1+|c| by positivity)
  let K := {t : AzInterval | |t.val| ≤ ρ}
  have hk : IsCompact K := (isClosed_le (show Continuous (fun t : AzInterval => |t.val|) by
    fun_prop) continuous_const).isCompact
  let V := {z : ℝ × AzInterval |
    z.1 < dist (azTheta z.2.val) c - a ∨ ‖f z.2‖ < ε}
  have hu : ({0}:Set ℝ) ×ˢ K ⊆ interior V := by
    rintro ⟨r,t⟩ ⟨hr,ht⟩
    change r = 0 at hr
    subst r
    have ht' : |t.val| < 1 := lt_of_le_of_lt ht hρ'
    rw [mem_interior_iff_mem_nhds]
    by_cases h : azTheta t.val ∈ Metric.closedBall c a
    · have hc : ContinuousAt (fun z : ℝ × AzInterval => ‖f z.2‖) (0,t) := by fun_prop
      have he : ‖f t‖ < ε := by rw [hf t ht' h,norm_zero]; exact hε
      exact (hc.eventually (gt_mem_nhds he)).mono fun _ h => Or.inr h
    · rw [Metric.mem_closedBall] at h
      have hval : ContinuousAt (fun z : ℝ × AzInterval => z.2.val) (0,t) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      have hc : ContinuousAt (fun z : ℝ × AzInterval => azTheta z.2.val) (0,t) :=
        ContinuousAt.comp (f := fun z : ℝ × AzInterval => z.2.val) (g := azTheta)
          (x := ((0:ℝ),t)) (azThetaCont ht') hval
      have hv : ContinuousAt (fun z : ℝ × AzInterval =>
          dist (azTheta z.2.val) c - a - z.1) (0,t) :=
        ((hc.dist continuousAt_const).sub continuousAt_const).sub continuous_fst.continuousAt
      have he : 0 < dist (azTheta t.val) c - a - 0 := by linarith
      exact (hv.eventually (lt_mem_nhds he)).mono fun _ ht => Or.inl (sub_pos.mp ht)
  obtain ⟨u,v,uo,_,hu',hv',huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hu
  have hm : u ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (uo.mem_nhds (hu' (Set.mem_singleton _)))
  have ht0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ u ∧ 0 < δ ∧ δ < 1 := by
    filter_upwards [hm,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with δ hδ hδ' hδ''
    exact ⟨hδ,hδ',hδ''⟩
  obtain ⟨δ,hδ,hδ',hδ''⟩ := ht0.exists
  refine ⟨δ,hδ',?_⟩
  intro t ht h
  rw [Metric.mem_closedBall] at h
  have htK : t ∈ K := by
    apply hh _ ht
    rw [Real.dist_eq] at h
    have htri := abs_add_le (azTheta t.val - c) c
    rw [sub_add_cancel] at htri
    linarith
  have hv : δ < dist (azTheta t.val) c - a ∨ ‖f t‖ < ε :=
    (show (δ,t) ∈ V from interior_subset (huv (show (δ,t) ∈ u ×ˢ v from ⟨hδ,hv' htK⟩)))
  exact (hv.resolve_left (by linarith)).le

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandTight (m : AzCalculus D F) {c a : ℝ} (ha : 0 ≤ a) {y : H}
    (h : ∀ δ : ℝ, 0 < δ → AzBand m (Metric.closedBall c (a+δ)) y) :
    AzBand m (Metric.closedBall c a) y := by
  intro f hf
  by_contra hn
  let ε := ‖m.ev f y‖/(‖y‖+1)
  have he : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by positivity)
  obtain ⟨δ,hδ,hnear⟩ := azBandNear ha hf he
  have ha' : 0 ≤ a+δ/2 := by positivity
  have hab : a+δ/2 < a+δ := by linarith
  let g := azFlat c _ _ ha' hab
  have hfix : m.ev (azLift g.toAzMask) y = y :=
    azBandFix m (h _ (by linarith : 0 < δ/2)) (fun t ht hu =>
      (azLiftApply _ t ht).trans (azFlatOne c ha' hab _ hu))
  have hnorm : ‖f * azLift g.toAzMask‖ ≤ ε := by
    apply (ContinuousMap.norm_le _ he.le).mpr
    intro t
    change ‖f t * azLiftFn g.toAzMask t‖ ≤ _
    rw [azLiftFn]
    split
    · next ht =>
      by_cases hu : azTheta t.val ∈ Metric.closedBall c (a+δ)
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (azFlatBound c ha' hab _)).trans
          (hnear t ht hu)
      · unfold g
        rw [azFlatZero c ha' hab _ hu,mul_zero,norm_zero]
        exact he.le
    · rw [mul_zero,norm_zero]
      exact he.le
  have hp : ‖m.ev f y‖ ≤ ε * ‖y‖ := by
    have hb := ((m.ev (f * azLift g.toAzMask)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((NonUnitalStarAlgHom.norm_apply_le m.ev _).trans hnorm)
        (norm_nonneg _))
    rw [map_mul,mul_apply_eq_comp,hfix] at hb
    exact hb
  exact (lt_irrefl ‖m.ev f y‖) (hp.trans_lt
    ((mul_lt_mul_of_pos_left (show ‖y‖ < ‖y‖+1 by linarith) he).trans_eq
      (div_mul_cancel₀ _ (by positivity))))

theorem azBandStar (d : AzSystem m R x) {u a : ℝ} (ha : 0 ≤ a)
    {A : H →L[ℂ] H} (hA : A ∈ R) (h : AzBand m (Metric.closedBall u a) (A x)) :
    AzBand m (Metric.closedBall (-u) a) (star A x) := by
  apply azBandTight m ha
  intro δ hδ
  have hh : a < a+δ := by linarith
  let g := azFlat u a (a+δ) ha hh
  have hfix : azFilter d g A = A := azFilterFix d g hA h (azFlatOne u ha hh)
  have hv : azFilter d (azConjTransfer g) (star A) = star A := by
    rw [← azFilterAdjoint,hfix]
  rw [← hv]
  apply azFilterBand
  intro t ht
  change star (g.f (-t)) = 0
  rw [star_eq_zero]
  apply azFlatZero
  rw [Metric.mem_closedBall,Real.dist_eq,show -t-u = -(t+u) by ring,abs_neg]
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_neg_eq_add] using ht

end PureSW
end
