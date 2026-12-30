import SWStart.PacketSignal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

open MeasureTheory

theorem azFilterStarTranslate (d : AzSystem m R x) (g : AzTransfer) (A : H →L[ℂ] H) (s : ℝ) :
    star (azFilter d (azTranslate g s) A) =
      azFilter d (azTranslate (azConjTransfer g) (-s)) (star A) := by
  rw [azFilterAdjoint]
  apply ContinuousLinearMap.ext
  intro y
  rw [azFilterApply,azFilterApply]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change star (g.w t * azChar (-s) t) • _ = (star (g.w t) * azChar (- -s) t) • _
  rw [star_mul,mul_comm,azCharStar]
  simp only [azChar,neg_mul,mul_neg,neg_neg]

theorem azColumnEnergySingle (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) (y : H) :
    (∫ s, azFejer r s * ‖azFilter d (azTranslate g s) A y‖^2) ≤
      (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
  obtain ⟨B,hB⟩ := hg.1
  have hh := azEnergyBound (azSignalInt d g A y) (azSignalBound d g A y hB) hr
  simp only [azSignalFT] at hh
  refine hh.trans ?_
  have h₁ := azSquareInt (azSignalInt d g A y) (azSignalBound d g A y hB)
  have h₂ := (azWindowVolInt hg).mul_const (‖A‖^2 * ‖y‖^2)
  calc
    _ ≤ ∫ t, ‖g.w t‖^2 * (‖A‖^2 * ‖y‖^2) := by
      refine integral_mono h₁ h₂ fun t => ?_
      rw [azSignal,norm_smul,mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) ((azOrbit m d.dense A).norm t y) 2).trans_eq
          (mul_pow _ _ _)) (sq_nonneg _)
    _ = _ := by rw [integral_mul_const,← mul_assoc]; rfl

theorem azRowEnergySingle (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) (y : H) :
    (∫ s, azFejer r s * ‖star (azFilter d (azTranslate g s) A) y‖^2) ≤
      (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
  have hint := azEnergyInt (azSignalInt d (azConjTransfer g) (star A) y) r
  have he := azReverseInt hint
  simp only [azFejerNeg,azSignalFT] at he
  simp only [azFilterStarTranslate]
  rw [he]
  simpa only [azWindowVolConj,norm_star] using
    azColumnEnergySingle d (azWindowRegularConj hg) (star A) hr y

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

theorem azSamplingResponse (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A : H →L[ℂ] H) {f : ℝ → H} (h : Integrable f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    (hc : ∀ t, t ≠ 0 → ContinuousAt f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s q : K → ℝ), (∀ k, 0 ≤ q k) ∧
      (∀ y, (∑ k, q k * ‖azFilter d (azTranslate g (s k)) A y‖^2) ≤
        (azWindowVol g * ‖A‖^2 + ε) * ‖y‖^2) ∧
      (∀ y, (∑ k, q k * ‖star (azFilter d (azTranslate g (s k)) A) y‖^2) ≤
        (azWindowVol g * ‖A‖^2 + ε) * ‖y‖^2) ∧
      (∫ t, ‖f t‖^2) ≤ (∑ k, q k * ‖azHFT f (s k)‖^2) + 2 * ε := by
  obtain ⟨r,hr,hl⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0)
    ((azEnergyLimit h hb hc).eventually (lt_mem_nhds
      (sub_lt_self (∫ t, ‖f t‖^2) hε)))).exists
  let X := fun s => azFilter d (azTranslate g s) A
  have hX : Continuous X := azFilterCont _ _ _
  have hXb (s : ℝ) : ‖X s‖ ≤ (∫ t, ‖g.w t‖) * ‖A‖ := by
    simpa only [azTranslateNorm] using azFilterNorm d (azTranslate g s) A
  have hYb (s : ℝ) : ‖star (X s)‖ ≤ (∫ t, ‖g.w t‖) * ‖A‖ := by
    rw [norm_star]; exact hXb s
  have hXc (y : H) :
      (∫ s, azFejer r s * ∑ _i : Unit, ‖X s y‖^2) ≤ (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
    simpa only [Fintype.sum_unique] using azColumnEnergySingle d hg A hr y
  have hYc (y : H) :
      (∫ s, azFejer r s * ∑ _i : Unit, ‖star (X s) y‖^2) ≤ (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
    simpa only [Fintype.sum_unique] using azRowEnergySingle d hg A hr y
  obtain ⟨K,hK,s,q,hq,hP,hQ,hZ⟩ := azSampleColumns (ι := Unit)
    (X := fun _ => X) (Y := fun _ t => star (X t)) (v := fun _ => azHFT f)
    (fun _ => hX) (fun _ => hX.star) (fun _ => azHFTCont h)
    (a := fun _ => (∫ t, ‖g.w t‖) * ‖A‖) (b := fun _ => (∫ t, ‖g.w t‖) * ‖A‖)
    (c := fun _ => ∫ t, ‖f t‖) (fun _ => hXb) (fun _ => hYb)
    (fun _ => azHFTBound f) (azFejerInt r) (azFejerNonneg hr) hXc hYc hε
  simp only [Fintype.sum_unique] at hP hQ hZ
  refine ⟨K,hK,s,q,hq,hP,hQ,?_⟩
  linarith [hl.le.trans hZ]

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

def azResponse (d : AzSystem m R x) (g : AzTransfer) (A a b p : H →L[ℂ] H) (t : ℝ) :=
  p (azSignal d g A (b x) t - a (azSignal d g A x t))

theorem azResponseInt (d : AzSystem m R x) (g : AzTransfer) (A a b p : H →L[ℂ] H) :
    Integrable (azResponse d g A a b p) :=
  p.integrable_comp ((azSignalInt d g A (b x)).sub
    (a.integrable_comp (azSignalInt d g A x)))

theorem azResponseCont (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a b p : H →L[ℂ] H) (t : ℝ) (ht : t ≠ 0) :
    ContinuousAt (azResponse d g A a b p) t :=
  p.continuous.continuousAt.comp ((azSignalCont d hg A (b x) t ht).sub
    (a.continuous.continuousAt.comp (azSignalCont d hg A x t ht)))

theorem azResponseBound (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (A a b p : H →L[ℂ] H) : ∃ B, ∀ t, ‖azResponse d g A a b p t‖ ≤ B := by
  obtain ⟨c,hc⟩ := hg.1
  refine ⟨‖p‖ * (c * (‖A‖ * ‖b x‖) + ‖a‖ * (c * (‖A‖ * ‖x‖))),fun t => ?_⟩
  refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add (azSignalBound d g _ _ hc t)
    ((a.le_opNorm _).trans ?_))
  exact mul_le_mul_of_nonneg_left (azSignalBound d g _ _ hc t) (norm_nonneg _)

theorem azResponseFT (d : AzSystem m R x) (g : AzTransfer) (A a b p : H →L[ℂ] H) (s : ℝ) :
    azHFT (azResponse d g A a b p) s =
      p ((azFilter d (azTranslate g s) A * b - a * azFilter d (azTranslate g s) A) x) := by
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,← azSignalFT,← azSignalFT]
  have h₁ := azHFTInt (azSignalInt d g A (b x)) s
  have h₂ := azHFTInt (azSignalInt d g A x) s
  unfold azHFT
  rw [← a.integral_comp_comm h₂,← integral_sub h₁ (a.integrable_comp h₂)]
  refine Eq.trans ?_ (p.integral_comp_comm (h₁.sub (a.integrable_comp h₂)))
  apply integral_congr_ae
  filter_upwards with t
  simp only [azResponse,map_smul,Pi.sub_apply,← smul_sub]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open MeasureTheory

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {D F : H →L[ℂ] H}
  {m : AzCalculus D F}

omit [DecidableEq ι] in
theorem rad_sample_div (q : ι → ℝ) (V : ℝ) (p : ι → ℝ) :
    (∑ i, q i / V * p i) = (∑ i, q i * p i) / V := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Normalized sampling of a vector-valued function together with the two
square sums of a filtered operator. -/
theorem azSampleNormalized (d : AzSystem m R x) {g : AzTransfer} (hg : AzWindowRegular g)
    (hv : 0 < azWindowVol g) (A : H →L[ℂ] H) {f : ℝ → H} (hf : Continuous f)
    {B : ℝ} (hb : ∀ s, ‖f s‖ ≤ B) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s q : K → ℝ), (∀ k, 0 ≤ q k) ∧
      (∀ z, (∑ k, q k * ‖azFilter d (azTranslate g (s k)) A z‖^2) ≤
        (‖A‖^2+1) * ‖z‖^2) ∧
      (∀ z, (∑ k, q k * ‖star (azFilter d (azTranslate g (s k)) A) z‖^2) ≤
        (‖A‖^2+1) * ‖z‖^2) ∧
      (∫ t, azFejer r t * ‖f t‖^2) / azWindowVol g ≤ (∑ k, q k * ‖f (s k)‖^2) + ε := by
  let V := azWindowVol g
  let η := V * min 1 ε
  have he : 0 < η := mul_pos hv (lt_min one_pos hε)
  let X := fun s => azFilter d (azTranslate g s) A
  have hX : Continuous X := azFilterCont _ _ _
  have hXb (s : ℝ) : ‖X s‖ ≤ (∫ t, ‖g.w t‖) * ‖A‖ := by
    simpa only [azTranslateNorm] using azFilterNorm d (azTranslate g s) A
  have hYb (s : ℝ) : ‖star (X s)‖ ≤ (∫ t, ‖g.w t‖) * ‖A‖ := by
    rw [norm_star]; exact hXb s
  have hXc (y : H) :
      (∫ s, azFejer r s * ∑ _i : Unit, ‖X s y‖^2) ≤ (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
    simpa only [Fintype.sum_unique] using azColumnEnergySingle d hg A hr y
  have hYc (y : H) :
      (∫ s, azFejer r s * ∑ _i : Unit, ‖star (X s) y‖^2) ≤ (azWindowVol g * ‖A‖^2) * ‖y‖^2 := by
    simpa only [Fintype.sum_unique] using azRowEnergySingle d hg A hr y
  obtain ⟨K,hK,s,q,hq,hP,hQ,hZ⟩ := azSampleColumns (ι := Unit)
    (X := fun _ => X) (Y := fun _ t => star (X t)) (v := fun _ => f)
    (fun _ => hX) (fun _ => hX.star) (fun _ => hf)
    (a := fun _ => (∫ t, ‖g.w t‖) * ‖A‖) (b := fun _ => (∫ t, ‖g.w t‖) * ‖A‖)
    (c := fun _ => B) (fun _ => hXb) (fun _ => hYb)
    (fun _ => hb) (azFejerInt r) (azFejerNonneg hr) hXc hYc he
  simp only [Fintype.sum_unique] at hP hQ hZ
  have hres (p : K → ℝ) (z : H)
      (h : (∑ k, q k * p k) ≤ (V * ‖A‖^2 + η) * ‖z‖^2) :
      (∑ k, q k/V * p k) ≤ (‖A‖^2+1) * ‖z‖^2 := by
    rw [rad_sample_div]
    apply (div_le_iff₀ hv).mpr
    have hl : η ≤ V := mul_le_of_le_one_right hv.le (min_le_left _ _)
    refine h.trans ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hl) (sq_nonneg _)).trans_eq ?_)
    unfold V
    ring
  refine ⟨K,hK,s,(fun k => q k/V),fun k => div_nonneg (hq k) hv.le,
    fun z => hres _ z (hP z),fun z => hres _ z (hQ z),?_⟩
  rw [rad_sample_div]
  have hη : η ≤ V*ε := mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le
  have hh := div_le_div_of_nonneg_right (hZ.trans (add_le_add le_rfl hη)) hv.le
  rw [add_div,mul_div_cancel_left₀ _ hv.ne'] at hh
  exact hh
end PureSW
end
