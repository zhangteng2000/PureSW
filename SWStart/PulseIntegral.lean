import SWStart.PulseColumn

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azWeightCauchy {b u : ℝ → ℝ} (hb : Integrable b) (hn : ∀ t, 0 ≤ b t)
    (hu : Continuous u) {B : ℝ} (hB : ∀ t, ‖u t‖ ≤ B) :
    (∫ t, b t * u t)^2 ≤ (∫ t, b t) * ∫ t, b t * (u t)^2 := by
  have hi : Integrable (fun t => b t * u t) :=
    hb.mul_bdd hu.aestronglyMeasurable (c := B) (ae_of_all _ hB)
  have hj : Integrable (fun t => b t * (u t)^2) :=
    hb.mul_bdd (hu.pow 2).aestronglyMeasurable (c := B^2)
      (ae_of_all _ fun t => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB t) _)
  let D := ∫ t, b t
  let L := ∫ t, b t * u t
  let E := ∫ t, b t * (u t)^2
  have hd : 0 ≤ D := integral_nonneg hn
  change L^2 ≤ D * E
  rcases hd.eq_or_lt with hD|hD
  · have hz : ‖L‖ ≤ D*B := by
      unfold D L
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hb.mul_const B) (ae_of_all _ fun t => ?_)
      rw [norm_mul,Real.norm_of_nonneg (hn t)]
      exact mul_le_mul_of_nonneg_left (hB t) (hn t)
    rw [← hD,zero_mul] at hz
    rw [norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)),← hD]
    simp
  have hz : 0 ≤ D^2 * E - (2*D*L) * L + L^2 * D := by
    have hk : Integrable (fun t => D^2 * (b t * (u t)^2) - (2*D*L) * (b t * u t)) :=
      (hj.const_mul _).sub (hi.const_mul _)
    have he : 0 ≤ ∫ t, D^2 * (b t * (u t)^2) - (2*D*L) * (b t * u t) + L^2 * b t := by
      apply integral_nonneg
      intro t
      exact (mul_nonneg (hn t) (sq_nonneg (D*u t-L))).trans_eq (by ring)
    rw [integral_add hk (hb.const_mul _),integral_sub (hj.const_mul _) (hi.const_mul _),
      integral_const_mul (D^2),integral_const_mul (2*D*L),integral_const_mul (L^2)] at he
    exact he
  apply le_of_mul_le_mul_left _ hD
  linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPairActionCont (A : AzFamily H) {Y : ℝ → H} (hY : Continuous Y) :
    Continuous (fun z : ℝ × ℝ => A.T z.2 (Y z.1)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp
    ((hY.comp continuous_fst).tendsto t)).const_mul A.bound
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    (((A.cont (Y t.1)).comp continuous_snd).tendsto t)
  have ht := h₁.add h₂
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro z
  calc
    _ = ‖A.T z.2 (Y z.1-Y t.1) + (A.T z.2 (Y t.1)-A.T t.2 (Y t.1))‖ := by
      rw [map_sub,sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (A.norm _ _) le_rfl)

theorem azActionBound (A : AzFamily H) {Y : ℝ → H} {B : ℝ}
    (hb : ∀ s, ‖Y s‖ ≤ B) (v s : ℝ) :
    ‖A.T v (Y s)‖ ≤ A.bound * B :=
  (A.norm _ _).trans (mul_le_mul_of_nonneg_left (hb _) A.nonneg)

def azActionSq (A : AzFamily H) (Y : ℝ → H) (w b : ℝ → ℝ) (s v : ℝ) : ℝ :=
  w s * b v * ‖A.T v (Y s)‖^2

theorem azActionSqInt (A : AzFamily H) {Y : ℝ → H} (hY : Continuous Y)
    {B : ℝ} (hB : ∀ s, ‖Y s‖ ≤ B) {w b : ℝ → ℝ} (hw : Integrable w) (hb : Integrable b) :
    Integrable (Function.uncurry (azActionSq A Y w b)) (volume.prod volume) := by
  exact (hw.mul_prod hb).mul_bdd ((azPairActionCont A hY).norm.pow 2).aestronglyMeasurable
    (c := (A.bound * B)^2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (azActionBound A hB _ _) _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPulsePoint (A : AzFamily H) {M ρ p : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1)
    (h : ∀ y r, A.T r y =
      ∫ t, (azFlat p ρ (2*ρ) hρ.le (by linarith)).w t • A.T (r+t) y)
    (y : H) (s : ℝ) (hs : M < |s| → y = 0) :
    ‖A.T (-s) y - azChar p (-s) • A.T 0 y‖^2 ≤
      (∫ t, azEnvelopeErr M ρ t) * ∫ t, azEnvelopeErr M ρ t * ‖A.T t y‖^2 := by
  by_cases hl : |s| ≤ M
  · let g := azFlat p ρ (2*ρ) hρ.le (by linarith)
    have hi (r : ℝ) : Integrable (fun t => g.w t • A.T (r+t) y) :=
      g.int.smul_bdd (A.bound * ‖y‖)
        ((A.cont y).comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t => A.norm _ _)
    rw [azPulseResidue (v := fun t => A.T t y) (g := g) hi (h y) p (-s)]
    have hb := azEnvelopeErrInt hM hρ
    have hn := azEnvelopeErrPos hM hρ hρ'
    have hu (t) : ‖‖A.T t y‖‖ ≤ A.bound * ‖y‖ := by rw [norm_norm]; exact A.norm _ _
    have hk : Integrable (fun t => azEnvelopeErr M ρ t * ‖A.T t y‖) :=
      hb.mul_bdd (A.cont y).norm.aestronglyMeasurable (c := A.bound * ‖y‖) (ae_of_all _ hu)
    refine le_trans ?_ (azWeightCauchy hb hn (A.cont y).norm hu)
    refine pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le hk
      (ae_of_all _ fun t => ?_)) 2
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (azEnvelopeErrBound hρ hρ' (s := -s) (by rwa [abs_neg]) p t) (norm_nonneg _)
  · simp [hs (not_le.mp hl)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azActionLeft (A : AzFamily H) (Y : ℝ → H) (w b : ℝ → ℝ) (s : ℝ) :
    (∫ v, azActionSq A Y w b s v) = w s * ∫ v, b v * ‖A.T v (Y s)‖^2 := by
  simp only [azActionSq,mul_assoc,integral_const_mul]

theorem azActionRight (A : AzFamily H) (Y : ℝ → H) (w b : ℝ → ℝ) (v : ℝ) :
    (∫ s, azActionSq A Y w b s v) = b v * ∫ s, w s * ‖A.T v (Y s)‖^2 := by
  have he (s : ℝ) : azActionSq A Y w b s v = b v * (w s * ‖A.T v (Y s)‖^2) := by
    unfold azActionSq
    ring
  simp only [he,integral_const_mul]

theorem azPulseOuterInt (A : AzFamily H) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1) {Y : ℝ → H} (hY : Continuous Y) {B : ℝ} (hb : ∀ s, ‖Y s‖ ≤ B)
    {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun v => azEnvelopeErr M ρ v * ∫ s, w s * ‖A.T v (Y s)‖^2) := by
  have hi := (azActionSqInt A hY hb hw (azEnvelopeErrInt hM hρ)).integral_prod_right
  simp only [← azActionRight A Y w (azEnvelopeErr M ρ)]
  exact hi

theorem azPulseInnerInt (A : AzFamily H) (p : ℝ) {Y : ℝ → H} (hY : Continuous Y)
    {B : ℝ} (hb : ∀ s, ‖Y s‖ ≤ B) {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun s => w s * ‖A.T (-s) (Y s) - azChar p (-s) • A.T 0 (Y s)‖^2) := by
  have hc : Continuous (fun s => A.T (-s) (Y s)) :=
    (azPairActionCont A hY).comp (continuous_id.prodMk continuous_neg)
  have hd := (hc.sub (((azCharCont p).comp continuous_neg).smul
    ((A.T 0).continuous.comp hY))).norm.pow 2
  refine hw.mul_bdd hd.aestronglyMeasurable (c := (2*(A.bound*B))^2) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,azCharNorm,one_mul,two_mul]
  exact add_le_add (azActionBound A hb _ _) (azActionBound A hb _ _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azPulseErrorIntegral (A : AzFamily H) {M ρ p : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1)
    (h : ∀ y r, A.T r y =
      ∫ t, (azFlat p ρ (2*ρ) hρ.le (by linarith)).w t • A.T (r+t) y)
    {Y : ℝ → H} (hY : Continuous Y) {B : ℝ} (hb : ∀ s, ‖Y s‖ ≤ B)
    (hs : ∀ s, M < |s| → Y s = 0)
    {w : ℝ → ℝ} (hw : Integrable w) (hn : ∀ s, 0 ≤ w s) :
    (∫ s, w s * ‖A.T (-s) (Y s) - azChar p (-s) • A.T 0 (Y s)‖^2) ≤
      (∫ t, azEnvelopeErr M ρ t) *
      (∫ v, azEnvelopeErr M ρ v * ∫ s, w s * ‖A.T v (Y s)‖^2) := by
  let b := azEnvelopeErr M ρ
  let E := ∫ t, b t
  have hi := azActionSqInt A hY hb hw (azEnvelopeErrInt hM hρ)
  have hk : Integrable (fun s => ∫ v, azActionSq A Y w b s v) :=
    hi.integral_prod_left
  calc
    _ ≤ ∫ s, E * ∫ v, azActionSq A Y w b s v := by
      refine integral_mono (azPulseInnerInt A p hY hb hw) (hk.const_mul E) ?_
      intro s
      dsimp only
      rw [azActionLeft,mul_left_comm E]
      exact mul_le_mul_of_nonneg_left (azPulsePoint A hM hρ hρ' h (Y s) s (hs s)) (hn s)
    _ = _ := by
      rw [integral_const_mul,integral_integral_swap hi]
      simp only [azActionRight] <;> rfl

end PureSW
end
