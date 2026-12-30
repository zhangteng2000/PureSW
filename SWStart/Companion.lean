import SWStart.BandEstimate

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azFT (w : ℝ → ℂ) (u : ℝ) := ∫ t, w t * azChar u t

theorem azFTCont {w : ℝ → ℂ} (h : Integrable w) : Continuous (azFT w) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖)
    (F := fun x t : ℝ => w t * azChar x t) _ _ h.norm
  · apply ae_of_all
    intro t
    exact (show Continuous (fun x => w t * azChar x t) by unfold azChar; fun_prop).tendsto u
  · exact Eventually.of_forall fun x => (azCharIntegrable h x).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    apply ae_of_all
    intro t
    rw [norm_mul,azCharNorm,mul_one]

def azJoin (g : AzTransfer) (q : C(ℝ,ℂ)) (t v : ℝ) : ℂ :=
  (g.w t * q v) * azChar (-v) t

theorem azJoinInt (g : AzTransfer) (q : C(ℝ,ℂ)) (M : ℝ) :
    Integrable (Function.uncurry (azJoin g q))
      (volume.prod (volume.restrict (Ioc (-M) M))) := by
  have hq : Integrable q (volume.restrict (Ioc (-M) M)) := q.continuous.integrableOn_Ioc
  have hc : Continuous (fun z : ℝ × ℝ => azChar (-z.2) z.1) := by unfold azChar; fun_prop
  exact (g.int.mul_prod hq).mul_bdd hc.aestronglyMeasurable
    (c := 1) (ae_of_all _ (fun z => (azCharNorm _ _).le))

def azMixWeight (g : AzTransfer) (q : C(ℝ,ℂ)) (M t : ℝ) : ℂ :=
  ∫ v in Ioc (-M) M, azJoin g q t v

theorem azMixInt (g : AzTransfer) (q : C(ℝ,ℂ)) (M : ℝ) :
    Integrable (azMixWeight g q M) :=
  (azJoinInt g q M).integral_prod_left

theorem azMixFT (g : AzTransfer) (q : C(ℝ,ℂ)) (M u : ℝ) :
    azFT (azMixWeight g q M) u = ∫ v in Ioc (-M) M, q v * g.f (u-v) := by
  have hc : Continuous (fun z : ℝ × ℝ => azChar u z.1) :=
    (azCharCont u).comp continuous_fst
  have hint : Integrable
      (Function.uncurry (fun t v => azJoin g q t v * azChar u t))
      (volume.prod (volume.restrict (Ioc (-M) M))) :=
    (azJoinInt g q M).mul_bdd hc.aestronglyMeasurable
      (c := 1) (ae_of_all _ (fun z => (azCharNorm _ _).le))
  unfold azFT azMixWeight
  simp only [← integral_mul_const]
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have he : (fun t => azJoin g q t v * azChar u t) =
      fun t => q v * (g.w t * azChar (u-v) t) := by
    funext t
    rw [azJoin,mul_assoc,azCharAdd,neg_add_eq_sub]
    ring
  dsimp only
  rw [he,integral_const_mul,g.transform]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azMix (g : AzTransfer) (q : C(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M) : AzTransfer where
  f := azFT (azMixWeight g q M)
  cont := azFTCont (azMixInt g q M)
  support := by
    obtain ⟨N,hN,hg⟩ := g.support
    refine ⟨N+M,by positivity,?_⟩
    intro u hu
    rw [azMixFT]
    have he : ∀ᵐ v ∂volume.restrict (Ioc (-M) M), q v * g.f (u-v) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv' : |v| ≤ M := abs_le.mpr ⟨hv.1.le,hv.2⟩
      have htri := abs_add_le (u-v) v
      rw [sub_add_cancel] at htri
      rw [hg (u-v) (by linarith),mul_zero]
    exact (integral_congr_ae he).trans (integral_zero _ _)
  w := azMixWeight g q M
  int := azMixInt g q M
  transform _ := rfl

theorem azMixValue (g : AzTransfer) (q : C(ℝ,ℂ)) {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    (azMix g q M hM).f u = ∫ v in (-M)..M, q v * g.f (u-v) := by
  rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  exact azMixFT g q M u

def azHat : AzTransfer := azWindow 0 1 le_rfl zero_lt_one
def azExpWeight : C(ℝ,ℂ) := ⟨fun u => (Real.exp (-u):ℂ),by fun_prop⟩

theorem azHatEq (u : ℝ) : azHat.f u = (azTent 1 u:ℂ) := by
  change (((azTent 1 u - azTent 0 u)/(1-0):ℝ):ℂ) = _
  rw [show azTent 0 u = 0 by unfold azTent; rw [max_eq_right (by linarith [abs_nonneg u])]]
  simp

def azMass : ℝ := ∫ u, Real.exp u * azTent 1 u

theorem azMassSupport : Function.support (fun u => Real.exp u * azTent 1 u) ⊆ Icc (-1) 1 := by
  intro u hu
  by_contra hn
  have hh : 1 ≤ |u| := le_of_not_ge (fun h => hn (abs_le.mp h))
  exact hu (by simp [azTent,max_eq_right (sub_nonpos.mpr hh)])

theorem azMassPos : 0 < azMass := by
  have hc : Continuous (fun u => Real.exp u * azTent 1 u) := by unfold azTent; fun_prop
  have hs := hc.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc azMassSupport)
  exact integral_pos_of_integrable_nonneg_nonzero hc hs
    (fun t => mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    (x := 0) (by simp [azTent])

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azExpTransfer (B : ℝ) : AzTransfer :=
  azMix azHat azExpWeight (|B|+2) (by positivity)

theorem azExpTransferValue {B u : ℝ} (hu : |u| ≤ B) :
    (azExpTransfer B).f u = (azMass:ℂ) * (Real.exp (-u):ℂ) := by
  let M := |B| + 2
  let f := fun t => Real.exp t * azTent 1 t
  have hs : Function.support f ⊆ Ioc (u-M) (u- -M) := by
    intro t ht
    have he := azMassSupport ht
    unfold M
    have h := abs_le.mp (hu.trans (le_abs_self B))
    constructor <;> linarith [he.1,he.2]
  have he (t : ℝ) : azExpWeight t * azHat.f (u-t) = (f (u-t):ℂ) * (Real.exp (-u):ℂ) := by
    rw [azHatEq]
    change (Real.exp (-t):ℂ) * _ = _
    have ht : Real.exp (-t) = Real.exp (u-t) * Real.exp (-u) := by
      rw [← Real.exp_add,show u-t + -u = -t by ring]
    unfold f
    rw [ht,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [azExpTransfer,azMixValue]
  change (∫ v in (-M)..M, azExpWeight v * azHat.f (u-v)) = _
  simp only [he]
  have hh := intervalIntegral.integral_comp_sub_left (a := -M) (b := M) f u
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs] at hh
  rw [intervalIntegral.integral_of_le (by unfold M; linarith [abs_nonneg B] : -M ≤ M)] at hh ⊢
  rw [integral_mul_const,integral_complex_ofReal,hh]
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

def azCompanionConst (B : ℝ) :=
  ‖(azMass:ℂ)⁻¹‖ * ∫ s, ‖(azExpTransfer B).w s‖

def azCompanionMask (B : ℝ) : C(AzInterval,ℂ) :=
  (azMass:ℂ)⁻¹ • azLift (azExpTransfer B).toAzMask

theorem azCompanionExact {B : ℝ} (t : AzInterval) (ht : |t.val| < 1)
    (hu : |azTheta t.val| ≤ B) :
    azCompanionMask B t = (Real.exp (-azTheta t.val):ℂ) := by
  change (azMass:ℂ)⁻¹ * azLift (azExpTransfer B).toAzMask t = _
  rw [azLiftApply _ t ht,azExpTransferValue hu,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr azMassPos.ne')]

theorem azCompanion (d : StandardModular R x)
    {P : StarSubalgebra ℂ (H →L[ℂ] H)} (e : AzSystem d.m P x) (hp : P ≤ R)
    {A : H →L[ℂ] H} (hA : A ∈ P) {s a B : ℝ} (ha : 0 ≤ a) (hB : |s|+a ≤ B)
    (h : AzBand d.m (Metric.closedBall s a) (A x)) :
    ∃ T ∈ P, T x = d.j.J (A x) ∧ ‖T‖ ≤ azCompanionConst B * ‖A‖ ∧
      AzBand d.m (Metric.closedBall (-s) a) (T x) := by
  let T := (azMass:ℂ)⁻¹ • azFilter e (azExpTransfer B) (star A)
  have hT : T ∈ P := P.smul_mem (azFilterMem e _ (star_mem hA)) _
  have he : T x = d.m.ev (azCompanionMask B) (star A x) := by
    unfold T azCompanionMask
    rw [map_smul,smul_apply,smul_apply,azFilterAt]
  have hs := azBandStar e ha hA h
  refine ⟨T,hT,?_,?_,by rw [he]; exact azBandMap hs _⟩
  · rw [he]
    have hh : ∀ t : AzInterval, |t.val| < 1 →
        azTheta t.val ∈ Metric.closedBall (-s) a →
        azCompanionMask B t = (Real.exp (-azTheta t.val):ℂ) := by
      intro t ht hu
      apply azCompanionExact t ht
      rw [Metric.mem_closedBall,Real.dist_eq,sub_neg_eq_add,abs_le] at hu
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp (le_refl |s|)).1,(abs_le.mp (le_refl |s|)).2]
    have hz := azKMS d (hp (star_mem hA)) hs hh
    rw [star_star] at hz
    exact hz.symm
  · unfold T azCompanionConst
    rw [norm_smul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_star] using azFilterNorm e (azExpTransfer B) (star A)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azTranslateDual (g : AzTransfer) (s : ℝ) :
    azDual (azLift (azTranslate g s).toAzMask) =
      azLift (azTranslate (azConjTransfer g) (-s)).toAzMask := by
  apply ContinuousMap.ext
  intro t
  rw [azDual_apply]
  have hn : (azReflect t).val = -t.val := rfl
  by_cases ht : |t.val| < 1
  · have ht' : |(azReflect t).val| < 1 := by rw [hn,abs_neg]; exact ht
    rw [azLiftApply _ _ ht',azLiftApply _ _ ht,azTranslateValue,azTranslateValue,
      hn,azThetaNeg]
    change star (g.f (-azTheta t.val - s)) = star (g.f (-(azTheta t.val - -s)))
    rw [show -(azTheta t.val - -s) = -azTheta t.val - s by ring]
  · change star (azLiftFn _ _) = azLiftFn _ _
    rw [azLiftFn,azLiftFn,hn,abs_neg,if_neg ht,if_neg ht,star_zero]

theorem azFilteredCompanion (d : StandardModular R x)
    {P : StarSubalgebra ℂ (H →L[ℂ] H)} (e : AzSystem d.m P x)
    (g : AzTransfer) (s : ℝ) {A B : H →L[ℂ] H} (hb : B x = d.j.J (A x)) :
    azFilter e (azTranslate (azConjTransfer g) (-s)) B x =
      d.j.J (azFilter e (azTranslate g s) A x) := by
  rw [azFilterAt,azFilterAt,hb,d.J_ev,azTranslateDual]

def azRowTransfer := azConjTransfer (azExpTransfer 1)

theorem azRowTransferValue {t s : ℝ} (h : t ∈ Metric.closedBall (-s) 1) :
    (azTranslate azRowTransfer (-s)).f t =
      (azMass:ℂ) * (Real.exp s:ℂ) * (Real.exp t:ℂ) := by
  rw [azTranslateValue]
  change star ((azExpTransfer 1).f (-(t- -s))) = _
  rw [Metric.mem_closedBall,Real.dist_eq] at h
  rw [azExpTransferValue (by rwa [abs_neg] : |-(t- -s)| ≤ 1),neg_neg,
    sub_neg_eq_add,Real.exp_add,Complex.ofReal_mul,Complex.star_def,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azRowTransferEq (d : StandardModular R x)
    {P : StarSubalgebra ℂ (H →L[ℂ] H)} (e : AzSystem d.m P x) (hp : P ≤ R)
    {A B : H →L[ℂ] H} (ha : A ∈ P) (hb : B ∈ P) (he : B x = d.j.J (A x))
    {s : ℝ} (hs : AzBand d.m (Metric.closedBall s 1) (A x))
    (ht : AzBand d.m (Metric.closedBall (-s) 1) (B x)) :
    azFilter e (azTranslate azRowTransfer (-s)) B =
      ((azMass:ℂ) * (Real.exp s:ℂ)) • star A := by
  obtain ⟨f,hf⟩ := azBandContinuous s zero_le_one
    (f := fun u => (Real.exp (-u):ℂ)) (by fun_prop)
  have h1 : star A x = d.m.ev (azDual f) (B x) := by
    rw [he,← d.J_ev,← azKMS d (hp ha) hs hf,d.j.invol]
  apply sub_eq_zero.mp
  apply e.sep _ (P.sub_mem (azFilterMem e _ hb) (P.smul_mem (star_mem ha) _))
  rw [sub_apply,smul_apply,h1,azFilterAt,sub_eq_zero]
  rw [← smul_apply,← map_smul]
  apply azBandEq ht
  intro t hh hu
  change azLift (azTranslate azRowTransfer (-s)).toAzMask t =
    ((azMass:ℂ)*(Real.exp s:ℂ))*azDual f t
  rw [azLiftApply _ t hh,azRowTransferValue hu,azDual_apply]
  have he' : azTheta (azReflect t).val = -azTheta t.val := azThetaNeg _
  have hn : |(azReflect t).val| < 1 := by
    change |-t.val| < 1
    rwa [abs_neg]
  have hm : azTheta (azReflect t).val ∈ Metric.closedBall s 1 := by
    rw [he',Metric.mem_closedBall,Real.dist_eq,
      show -azTheta t.val-s = -(azTheta t.val- -s) by ring,abs_neg]
    exact (show |_ - _| ≤ _ by simpa [Metric.mem_closedBall,Real.dist_eq] using hu)
  rw [hf _ hn hm,he',neg_neg,Complex.star_def,Complex.conj_ofReal]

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

theorem azIntegralColumn {ι : Type*} [Fintype ι] (a : ι → ℝ → H)
    (ha : ∀ i, Integrable (a i)) (b : ℝ → ℝ) (hb : Integrable b)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t, Real.sqrt (∑ i, ‖a i t‖^2) ≤ b t * Real.sqrt C) :
    ∑ i, ‖∫ t, a i t‖^2 ≤ (∫ t, b t)^2 * C := by
  let r := fun i => ‖∫ t, a i t‖
  let L := ∑ i, r i ^ 2
  have hn : 0 ≤ L := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ht : L ≤ Real.sqrt L * ((∫ t, b t) * Real.sqrt C) := by
    calc
      _ ≤ ∑ i, ∫ t, r i * ‖a i t‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul,pow_two]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = ∫ t, ∑ i, r i * ‖a i t‖ :=
        (integral_finsetSum _ (fun i _ => (ha i).norm.const_mul (r i))).symm
      _ ≤ ∫ t, Real.sqrt L * (b t * Real.sqrt C) := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => (ha i).norm.const_mul (r i)))
          ((hb.mul_const _).const_mul _)
        intro t
        exact (Real.sum_mul_le_sqrt_mul_sqrt _ r (fun i => ‖a i t‖)).trans
          (mul_le_mul_of_nonneg_left (h t) (Real.sqrt_nonneg _))
      _ = _ := by rw [integral_const_mul,integral_mul_const]
  change L ≤ _
  have hw : 0 ≤ Real.sqrt L * ((∫ t, b t) * Real.sqrt C) := hn.trans ht
  have he := pow_le_pow_left₀ hn ht 2
  rw [mul_pow,Real.sq_sqrt hn,mul_pow,Real.sq_sqrt hc,pow_two L] at he
  rcases hn.eq_or_lt with hL|hL
  · rw [← hL]
    positivity
  exact le_of_mul_le_mul_left he hL

theorem azColumnFilterBound (d : AzSystem m R x) (g : AzTransfer)
    {ι : Type*} [Fintype ι] {A : ι → H →L[ℂ] H}
    (u : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y, ∑ i, ‖A i y‖^2 ≤ C * ‖y‖^2) (y : H) :
    ∑ i, ‖azFilter d (azTranslate g (u i)) (A i) y‖^2 ≤
      (∫ t, ‖g.w t‖)^2 * (C * ‖y‖^2) := by
  simp only [azFilterApply]
  refine azIntegralColumn _ (fun i => azFilterInt d _ (A i) y) _ g.int.norm
    (mul_nonneg hc (sq_nonneg _)) ?_
  intro t
  have hi (i : ι) :
      ‖(azTranslate g (u i)).w t • m.U t (A i (m.U (-t) y))‖^2 =
      ‖g.w t‖^2 * ‖A i (m.U (-t) y)‖^2 := by
    rw [norm_smul,unitary_preserves_norm (m.unitary t)]
    change (‖g.w t * azChar (-(u i)) t‖ * _)^2 = _
    rw [norm_mul,azCharNorm,mul_one,mul_pow]
  simp only [hi,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.sqrt_le_sqrt
  exact (h _).trans_eq (by rw [unitary_preserves_norm (m.unitary _)])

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

def azRowConst := (∫ t, ‖azRowTransfer.w t‖) / azMass

theorem azRowBoundTransfer (d : StandardModular R x)
    {P : StarSubalgebra ℂ (H →L[ℂ] H)} (e : AzSystem d.m P x) (hp : P ≤ R)
    {ι : Type*} [Fintype ι] {A B : ι → H →L[ℂ] H}
    (ha : ∀ i, A i ∈ P) (hb : ∀ i, B i ∈ P) (he : ∀ i, B i x = d.j.J (A i x))
    {s : ι → ℝ} (hs : ∀ i, AzBand d.m (Metric.closedBall (s i) 1) (A i x))
    (ht : ∀ i, AzBand d.m (Metric.closedBall (-(s i)) 1) (B i x))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y, ∑ i, ‖B i y‖^2 ≤ C * ‖y‖^2) (y : H) :
    ∑ i, ‖(Real.exp (s i):ℂ) • (star (A i) y)‖^2 ≤ azRowConst^2 * (C * ‖y‖^2) := by
  have hr := azColumnFilterBound e azRowTransfer (fun i => -(s i)) hc h y
  have hx (i : ι) := azRowTransferEq d e hp (ha i) (hb i) (he i) (hs i) (ht i)
  simp only [hx,smul_apply,mul_smul,norm_smul,mul_pow,← Finset.mul_sum,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos azMassPos] at hr
  apply le_of_mul_le_mul_left _ (pow_pos azMassPos 2)
  calc
    _ = _ := by simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := hr
    _ = _ := by unfold azRowConst; field_simp [azMassPos.ne']

end PureSW
end
