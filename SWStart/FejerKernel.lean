import SWStart.Companion

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azTentMass (r : ℝ) : ℝ := ∫ v, azTent r v

theorem azTentSupport (r : ℝ) : Function.support (azTent r) ⊆ Icc (-r) r := by
  intro u hu
  exact abs_le.mp (le_of_not_ge fun h => hu (max_eq_right (sub_nonpos.mpr h)))

theorem azTentMassPos {r : ℝ} (hr : 0 < r) : 0 < azTentMass r := by
  have hc : Continuous (azTent r) := by unfold azTent; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (azTentSupport r))
  exact integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun t => le_max_right _ _) (x := 0) (by simp [azTent,max_eq_left hr.le,hr.ne'])

def azFejer (r s : ℝ) : ℝ := (azTentMass r * azSincMass)⁻¹ * azSinc r s

def azTri (r t : ℝ) : ℝ := (azTentMass r)⁻¹ * azTent r t

theorem azFejerInt (r : ℝ) : Integrable (azFejer r) := (azSincIntegrable r).const_mul _
theorem azFejerMeas (r : ℝ) : Measurable (azFejer r) :=
  measurable_const.mul (azSincMeas r)
theorem azFejerNonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ azFejer r s :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (azTentMassPos hr).le azSincMassPos.le))
    (azSincNonneg r s)
theorem azTriCont (r : ℝ) : Continuous (azTri r) := by unfold azTri azTent; fun_prop
theorem azTriNonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ azTri r t :=
  mul_nonneg (inv_nonneg.mpr (azTentMassPos hr).le) (le_max_right _ _)
theorem azTriZero {r t : ℝ} (h : r ≤ |t|) : azTri r t = 0 := by
  rw [azTri,azTent,max_eq_right (sub_nonpos.mpr h),mul_zero]

theorem azFejerFT {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (∫ s, (azFejer r s:ℂ) * azChar u s) = (azTri r u:ℂ) := by
  simp only [azFejer,Complex.ofReal_mul,mul_assoc]
  rw [integral_const_mul,azSincValue,azTentValue hr.le,
    ← Complex.ofReal_mul,azTri]
  congr 1
  have h := azSincMassPos
  have h' := azTentMassPos hr
  field_simp

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azTriSymm (r t v : ℝ) : azTri r (v-t) = azTri r (t-v) := by
  rw [azTri,azTri,azTent,azTent,abs_sub_comm]

theorem azTriSupport (r t : ℝ) :
    Function.support (fun v => azTri r (t-v)) ⊆ Icc (t-r) (t+r) := by
  intro v hv
  have h : |t-v| < r := lt_of_not_ge fun h => hv (azTriZero h)
  rw [abs_lt] at h
  constructor <;> linarith

theorem azTriInt (r t : ℝ) : Integrable (fun v => azTri r (t-v)) :=
  ((azTriCont r).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (azTriSupport r t))

theorem azTriMass {r : ℝ} (hr : 0 < r) (t : ℝ) : (∫ v, azTri r (t-v)) = 1 := by
  have hs : Function.support (azTri r) ⊆ Ioc (t-(t+r+1)) (t-(t-r-1)) := by
    intro u hu
    have h : |u| < r := lt_of_not_ge fun h => hu (azTriZero h)
    rw [abs_lt] at h
    constructor <;> linarith
  have ht : Function.support (fun v => azTri r (t-v)) ⊆ Ioc (t-r-1) (t+r+1) := by
    intro v hv
    have h := azTriSupport r t hv
    constructor <;> linarith [h.1,h.2]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset ht,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_eq_integral_of_support_subset hs]
  change (∫ u, (azTentMass r)⁻¹ * azTent r u) = _
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (azTentMassPos hr).ne'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azHFT (f : ℝ → H) (s : ℝ) : H := ∫ t, azChar (-t) s • f t

theorem azHFTInt {f : ℝ → H} (h : Integrable f) (s : ℝ) :
    Integrable (fun t => azChar (-t) s • f t) := by
  have hc : Continuous (fun t => azChar (-t) s) := by unfold azChar; fun_prop
  exact h.bdd_smul 1 hc.aestronglyMeasurable (ae_of_all _ (fun t => (azCharNorm _ _).le))

theorem azHFTBound (f : ℝ → H) (s : ℝ) : ‖azHFT f s‖ ≤ ∫ t, ‖f t‖ := by
  unfold azHFT
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,azCharNorm,one_mul]

theorem azHFTCont {f : ℝ → H} (h : Integrable f) : Continuous (azHFT f) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (F := fun s t : ℝ => azChar (-t) s • f t) _ _ h.norm
  · apply ae_of_all
    intro t
    exact ((azCharCont (-t)).smul (continuous_const (y := f t))).tendsto s
  · exact Eventually.of_forall fun s => (azHFTInt h s).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro t
    rw [norm_smul,azCharNorm,one_mul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azFejerInversion {f : ℝ → H} (h : Integrable f) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s, ((azFejer r s:ℂ) * azChar t s) • azHFT f s) =
      ∫ v, (azTri r (t-v):ℂ) • f v := by
  have hc : Continuous (fun z : ℝ × ℝ => azChar (t-z.2) z.1) := by
    unfold azChar
    fun_prop
  let g := fun s v => ((azFejer r s:ℂ) * azChar (t-v) s) • f v
  have hi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have hb := ((azFejerInt r).ofReal (𝕜 := ℂ)).smul_prod h
    have hz := hb.bdd_smul 1 hc.aestronglyMeasurable
      (ae_of_all _ fun z => (azCharNorm _ _).le)
    change Integrable (fun z : ℝ × ℝ => azChar (t-z.2) z.1 • ((azFejer r z.1:ℂ) • f z.2))
      (volume.prod volume) at hz
    simp only [← mul_smul,mul_comm (azChar _ _)] at hz
    exact hz
  have hl (s : ℝ) : ((azFejer r s:ℂ) * azChar t s) • azHFT f s = ∫ v, g s v := by
    unfold azHFT
    rw [← integral_smul]
    simp only [g,← mul_smul,mul_assoc,azCharAdd,sub_eq_add_neg]
  have hu (v : ℝ) : (∫ s, g s v) = (azTri r (t-v):ℂ) • f v := by
    let L := ContinuousLinearMap.toSpanSingleton ℂ (f v)
    have he := L.integral_comp_comm
      (azCharIntegrable ((azFejerInt r).ofReal (𝕜:=ℂ)) (t-v))
    change (∫ s, g s v) = L (∫ s, (azFejer r s:ℂ) * azChar (t-v) s) at he
    rw [azFejerFT hr] at he
    exact he
  simp only [hl]
  rw [integral_integral_swap hi]
  simp only [hu]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azDot (y : H) : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)

theorem azDotApply (y z : H) : azDot y z = (⟪y,z⟫_ℂ).re := rfl

theorem azDotSymm (y z : H) : azDot y z = azDot z y := by
  rw [azDotApply,azDotApply,← inner_conj_symm]
  rfl

theorem azDotSelf (y : H) : azDot y y = ‖y‖^2 := by
  rw [azDotApply,inner_self_eq_norm_sq_to_K]
  change ((‖y‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem azDotBound (y z : H) : ‖azDot y z‖ ≤ ‖y‖ * ‖z‖ := by
  rw [azDotApply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem azDotReal (a : ℝ) (y z : H) : azDot y ((a:ℂ) • z) = a * azDot y z := by
  rw [azDotApply,azDotApply,inner_smul_right]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem azDotChar (a s t : ℝ) (y z : H) :
    azDot y (((a:ℂ) * azChar t s) • z) =
      a * azDot z (azChar (-t) s • y) := by
  rw [mul_smul,azDotReal,azDotSymm z,azDotApply,azDotApply,inner_smul_left,inner_smul_right]
  have he : (starRingEnd ℂ) (azChar (-t) s) = azChar t s := by
    change star _ = _
    rw [azCharStar]
    simp [azChar]
  rw [he]

end PureSW
end
