import SWStart.BandProduct

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandMap {I : Set ℝ} {y : H} (h : AzBand m I y) (f : C(AzInterval,ℂ)) :
    AzBand m I (m.ev f y) := by
  intro g hg
  rw [← mul_apply_eq_comp,← map_mul]
  exact h _ fun t ht hi => by change g t * f t = 0; rw [hg t ht hi,zero_mul]

theorem azBandEq {I : Set ℝ} {y : H} (h : AzBand m I y)
    {f g : C(AzInterval,ℂ)}
    (he : ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ I → f t = g t) :
    m.ev f y = m.ev g y := by
  have ht := h (f-g) (fun t ht hi => sub_eq_zero.mpr (he t ht hi))
  rw [map_sub,sub_apply] at ht
  exact sub_eq_zero.mp ht

theorem azBandNorm {I : Set ℝ} {y : H} (h : AzBand m I y)
    {f : C(AzInterval,ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ I → ‖f t‖ ≤ C) :
    ‖m.ev f y‖ ≤ C * ‖y‖ := by
  rcases hC.eq_or_lt with hC|hC
  · subst C
    rw [h f (fun t ht hi => norm_le_zero_iff.mp (hf t ht hi)),norm_zero,zero_mul]
  let g : C(AzInterval,ℂ) := ⟨fun t => ((C / max C ‖f t‖:ℝ):ℂ) * f t, by
    fun_prop (disch := intro t; positivity)⟩
  have he : m.ev f y = m.ev g y := by
    apply azBandEq h
    intro t ht hi
    change f t = ((C / max C ‖f t‖:ℝ):ℂ) * f t
    rw [max_eq_left (hf t ht hi),div_self hC.ne',Complex.ofReal_one,one_mul]
  have hn : ‖g‖ ≤ C := by
    apply (ContinuousMap.norm_le _ hC.le).mpr
    intro t
    change ‖((C / max C ‖f t‖:ℝ):ℂ) * f t‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ C / max C ‖f t‖)]
    exact (mul_le_mul_of_nonneg_left (le_max_right C ‖f t‖)
      (by positivity : 0 ≤ C / max C ‖f t‖)).trans_eq (div_mul_cancel₀ _ (by positivity))
  rw [he]
  exact ((m.ev g).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((NonUnitalStarAlgHom.norm_apply_le m.ev _).trans hn) (norm_nonneg _))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandPhase {a β : ℝ} (ha : 0 ≤ a) {y : H}
    (h : AzBand m (Metric.closedBall β a) y) (s : ℝ) :
    ‖m.U s y - azChar β s • y‖ ≤ min 2 (2*a*|s|) * ‖y‖ := by
  have hab : a < a+1 := by linarith
  let g := (azFlat β a (a+1) ha hab).toAzMask
  let f := azLift (azModulate g s) - azChar β s • azLift g
  have hfix : m.ev (azLift g) y = y :=
    azBandFix m h (fun t ht hu => (azLiftApply _ t ht).trans (azFlatOne β ha hab _ hu))
  have he : m.ev f y = m.U s y - azChar β s • y := by
    unfold f
    rw [map_sub,map_smul,← azModulateEv,sub_apply,mul_apply_eq_comp,smul_apply,hfix]
  rw [← he]
  apply azBandNorm h (by positivity)
  intro t ht hu
  change ‖azLift (azModulate g s) t - azChar β s * azLift g t‖ ≤ _
  rw [azLiftApply _ t ht,azLiftApply _ t ht]
  change ‖azChar (azTheta t.val) s * g.f (azTheta t.val) -
    azChar β s * g.f (azTheta t.val)‖ ≤ _
  rw [show g.f (azTheta t.val) = 1 from azFlatOne β ha hab _ hu,mul_one,mul_one]
  rw [Metric.mem_closedBall,Real.dist_eq] at hu
  have hb := azCharDiff (δ := a/2) (u := azTheta t.val) (β := β)
    (by linarith) (-s)
  rw [neg_neg,← azCharNeg,neg_neg,azOsc,abs_neg,show 4*(a/2) = 2*a by ring] at hb
  exact hb

theorem azBandFixed {y : H} (h : AzBand m (Metric.closedBall 0 0) y) (s : ℝ) :
    m.U s y = y := by
  have he := azBandPhase le_rfl h s
  simpa [azChar,sub_eq_zero] using he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azRootTheta {t : AzInterval} (ht : |t.val| < 1) :
    azRoot t * (Real.exp (-azTheta t.val) : ℂ) = 1-azCoord t := by
  have hp : 0 < 1+t.val := by linarith [(abs_lt.mp ht).1]
  have hm : 0 < 1-t.val := by linarith [(abs_lt.mp ht).2]
  have h0 : -azTheta t.val =
      (Real.log (1-t.val) - Real.log (1+t.val))/2 := by unfold azTheta; ring
  have he : Real.sqrt (1-t.val^2) * Real.exp (-azTheta t.val) = 1-t.val := by
    rw [h0,Real.exp_half,Real.exp_sub,Real.exp_log hp,Real.exp_log hm,
      ← Real.sqrt_mul (show 0 ≤ 1-t.val^2 by nlinarith)]
    have h : (1-t.val^2)*((1-t.val)/(1+t.val)) = (1-t.val)^2 := by field_simp; ring
    rw [h,Real.sqrt_sq hm.le]
  change (Real.sqrt (1-t.val^2):ℂ) * (Real.exp (-azTheta t.val):ℂ) = 1-(t.val:ℂ)
  rw [← Complex.ofReal_mul,he,Complex.ofReal_sub,Complex.ofReal_one]

theorem azKMS (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {I : Set ℝ} (h : AzBand d.m I (A x)) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ I →
      f t = (Real.exp (-azTheta t.val):ℂ)) :
    d.j.J (star A x) = d.m.ev f (A x) := by
  have he : d.F (d.j.J (star A x)) = (1-saDefect R x) (A x) := by
    rw [d.fj,saDefect_left x (star_mem hA),star_star]
  have hv : d.m.ev (azRoot * f) (A x) = d.m.ev (1-azCoord) (A x) := by
    apply azBandEq h
    intro t ht hu
    change azRoot t * f t = 1-azCoord t
    rw [hf t ht hu,azRootTheta ht]
  rw [map_mul,d.m.root,mul_apply_eq_comp,map_sub,map_one,d.m.coord] at hv
  have hx : Function.Injective d.F := by
    intro v w hw
    apply sub_eq_zero.mp
    apply ext_inner_left ℂ
    intro y
    apply d.dense_F.induction_on (p := fun y => ⟪y,v-w⟫_ℂ = ⟪y,0⟫_ℂ)
      y (isClosed_eq (by fun_prop) (by fun_prop))
    intro z
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      d.pair.fstar,map_sub,hw,sub_self,inner_zero_right,inner_zero_right]
  exact hx (he.trans hv.symm)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandContinuous (s : ℝ) {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → ℂ} (hf : Continuous f) :
    ∃ g : C(AzInterval,ℂ), ∀ t : AzInterval, |t.val| < 1 →
      azTheta t.val ∈ Metric.closedBall s a → g t = f (azTheta t.val) := by
  have hb : a < a+1 := by linarith
  let w := azFlat s a (a+1) ha hb
  let v : AzMask :=
    { f := fun u => f u * w.f u
      cont := hf.mul w.cont
      support := by
        obtain ⟨M,hM,hw⟩ := w.support
        exact ⟨M,hM,fun u hu => by rw [hw _ hu,mul_zero]⟩ }
  refine ⟨azLift v,?_⟩
  intro t ht hu
  rw [azLiftApply v t ht]
  change f (azTheta t.val) * (azFlat s a (a+1) ha hb).f (azTheta t.val) = _
  rw [azFlatOne s ha hb _ hu,mul_one]

theorem azBandKMSNorm (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {s a : ℝ} (ha : 0 ≤ a) (h : AzBand d.m (Metric.closedBall s a) (A x)) :
    ‖star A x‖ ≤ Real.exp (-s + a) * ‖A x‖ := by
  obtain ⟨g,hg⟩ := azBandContinuous s ha
    (f := fun u => (Real.exp (-u):ℂ)) (by fun_prop)
  rw [← d.j.norm,azKMS d hA h hg]
  apply azBandNorm h (Real.exp_pos _).le
  intro t ht hu
  rw [hg t ht hu,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hu
  linarith

theorem azBandKMSError (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {s a : ℝ} (ha : 0 ≤ a) (h : AzBand d.m (Metric.closedBall s a) (A x)) :
    ‖d.j.J (star A x) - (Real.exp (-s) : ℂ) • A x‖ ≤
      (Real.exp (-s+a) - Real.exp (-s-a)) * ‖A x‖ := by
  obtain ⟨g,hg⟩ := azBandContinuous s ha
    (f := fun u => (Real.exp (-u):ℂ)) (by fun_prop)
  have he : d.j.J (star A x) - (Real.exp (-s):ℂ) • A x =
      d.m.ev (g - (Real.exp (-s):ℂ) • 1) (A x) := by
    rw [map_sub,map_smul,map_one,sub_apply,smul_apply,one_apply_eq_self,azKMS d hA h hg]
  rw [he]
  apply azBandNorm h (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  intro t ht hu
  change ‖g t - (Real.exp (-s):ℂ) * 1‖ ≤ _
  rw [hg t ht hu,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hu
  have h1 := Real.exp_le_exp.mpr (show -s-a ≤ -azTheta t.val by linarith)
  have h2 := Real.exp_le_exp.mpr (show -azTheta t.val ≤ -s+a by linarith)
  have h3 := Real.exp_le_exp.mpr (show -s-a ≤ -s by linarith)
  have h4 := Real.exp_le_exp.mpr (show -s ≤ -s+a by linarith)
  constructor <;> linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandKMSLower (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {s a : ℝ} (ha : 0 ≤ a) (h : AzBand d.m (Metric.closedBall s a) (A x)) :
    Real.exp (-s - a) * ‖A x‖ ≤ ‖star A x‖ := by
  have ht := azBandKMSNorm d (star_mem hA) ha (azBandStar (azSystemOfStandard d) ha hA h)
  rw [star_star,neg_neg] at ht
  rw [show -s-a = -(s+a) by ring,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact ht

theorem azBandCentral {s a : ℝ} (ha : 0 ≤ a)
    (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    (h : AzBand d.m (Metric.closedBall s a) (A x)) (he : ‖star A x‖ = ‖A x‖)
    (hu : a < |s|) : A = 0 := by
  apply (azSystemOfStandard d).sep _ hA
  by_contra hv
  have hp := norm_pos_iff.mpr hv
  have hb := azBandKMSNorm d hA ha h
  have hl := azBandKMSLower d hA ha h
  rw [he] at hb hl
  rcases lt_abs.mp hu with hs | hs
  · have hh : Real.exp (-s+a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact hb.not_gt (mul_lt_of_lt_one_left hp hh)
  · have hh : 1 < Real.exp (-s-a) := Real.one_lt_exp_iff.mpr (by linarith)
    exact hl.not_gt (lt_mul_of_one_lt_left hp hh)

theorem azKMSExact (d : StandardModular R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {s : ℝ} (h : AzBand d.m (Metric.closedBall s 0) (A x)) :
    d.j.J (star A x) = (Real.exp (-s):ℂ) • A x := by
  have he := azBandKMSError d hA le_rfl h
  simpa [sub_eq_zero] using he

end PureSW
end
