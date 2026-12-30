import SWStart.FejerEnergy

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azConicIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (a w : K → ℝ),
      (∀ k, 0 ≤ w k) ∧ ‖(∑ k, w k • f (a k)) - (∫ t, f t)‖ < ε := by
  let S := {z : E | ∃ (s c : ℝ), 0 ≤ c ∧ c • f s = z}
  have hs : (∫ t, f t) ∈ closure (convexHull ℝ S) := by
    by_contra hn
    obtain ⟨L,t,hL,hb⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ S).closure isClosed_closure hn
    have hl (s c : ℝ) (hc : 0 ≤ c) : t < c * L (f s) := by
      have he : c • f s ∈ S := ⟨s,c,hc,rfl⟩
      simpa only [map_smul,smul_eq_mul] using hb _ (subset_closure (subset_convexHull ℝ S he))
    have ht : t < 0 := by simpa using hl 0 0 le_rfl
    have hy (s : ℝ) : 0 ≤ L (f s) := by
      by_contra! hz
      exact (hl s (t/L (f s)) (div_nonneg_of_nonpos ht.le hz.le)).ne
        (div_mul_cancel₀ _ hz.ne).symm
    rw [← L.integral_comp_comm h] at hL
    exact (hL.trans ht).not_ge (integral_nonneg hy)
  obtain ⟨Z,hZ,hd⟩ := Metric.mem_closure_iff.mp hs ε hε
  obtain ⟨K,hK,w,U,hw,h₁,hU,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hZ
  choose a c hc hu using hU
  refine ⟨K,hK,a,fun k => w k*c k,fun k => mul_nonneg (hw k) (hc k),?_⟩
  rw [dist_comm,dist_eq_norm] at hd
  simpa only [mul_smul,hu] using hd

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSampleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : Continuous f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    {w : ℝ → ℝ} (hw : Integrable w) (hn : ∀ t, 0 ≤ w t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s c : K → ℝ), (∀ k, 0 ≤ c k) ∧
      ∀ (L : E →L[ℝ] ℝ) (M : ℝ), 0 ≤ M → (∀ z, ‖L z‖ ≤ M * ‖z‖) →
        |(∑ k, c k * L (f (s k))) - (∫ t, w t * L (f t))| ≤ M * ε := by
  have hm : Integrable (fun t => w t • f t) :=
    hw.smul_bdd B h.aestronglyMeasurable (ae_of_all _ hb)
  obtain ⟨K,hK,s,c,hc,he⟩ := azConicIntegral hm hε
  refine ⟨K,hK,s,fun k => c k * w (s k),fun k => mul_nonneg (hc k) (hn _),?_⟩
  intro L M hM hL
  have hh := (hL _).trans (mul_le_mul_of_nonneg_left he.le hM)
  rw [map_sub,map_sum,← L.integral_comp_comm hm] at hh
  simpa only [map_smul,smul_eq_mul,Real.norm_eq_abs,mul_assoc] using hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev AzTriple (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) × (H →L[ℂ] H) × ℝ

def azTripleX : AzTriple H →L[ℝ] (H →L[ℂ] H) := ContinuousLinearMap.fst ℝ _ _
def azTripleY : AzTriple H →L[ℝ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def azTripleZ : AzTriple H →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

theorem azTripleXBound (p : AzTriple H) : ‖azTripleX p‖ ≤ ‖p‖ := le_max_left _ _
theorem azTripleYBound (p : AzTriple H) : ‖azTripleY p‖ ≤ ‖p‖ :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem azTripleZBound (p : AzTriple H) : ‖azTripleZ p‖ ≤ 1 * ‖p‖ := by
  rw [one_mul]
  exact (le_max_right _ _).trans (le_max_right _ _)

def azQForm (y : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  (azDot y).comp ((ContinuousLinearMap.apply ℂ H y).restrictScalars ℝ)

theorem azQFormBound (y : H) (A : H →L[ℂ] H) : ‖azQForm y A‖ ≤ ‖y‖^2 * ‖A‖ := by
  refine (azDotBound y (A y)).trans ?_
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)).trans_eq (by ring)

theorem azQFormApply (y : H) (A : H →L[ℂ] H) : azQForm y (star A * A) = ‖A y‖^2 := by
  change azDot y (star A (A y)) = _
  rw [azDotApply,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact azDotSelf _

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

theorem azFilterDiff (d : AzSystem m R x) (g h : AzTransfer) (a : H →L[ℂ] H) :
    ‖azFilter d g a - azFilter d h a‖ ≤ (∫ t, ‖g.w t - h.w t‖) * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (integral_nonneg (fun t =>
    norm_nonneg _)) (norm_nonneg _)) ?_
  intro y
  rw [sub_apply,azFilterApply,azFilterApply,
    ← integral_sub (azFilterInt d g a y) (azFilterInt d h a y)]
  refine (norm_integral_le_of_norm_le (((g.int.sub h.int).norm.mul_const ‖a‖).mul_const ‖y‖)
    (ae_of_all _ fun t => ?_)).trans_eq ?_
  · rw [← sub_smul,norm_smul,unitary_preserves_norm (m.unitary t),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((a.le_opNorm _).trans_eq
      (by rw [unitary_preserves_norm (m.unitary (-t))])) (norm_nonneg _)
  · rw [integral_mul_const,integral_mul_const]
    rfl

theorem azTranslateWeightNorm (g : AzTransfer) (s t : ℝ) :
    ‖(azTranslate g s).w t‖ = ‖g.w t‖ := by
  change ‖g.w t * azChar (-s) t‖ = _
  rw [norm_mul,azCharNorm,mul_one]

theorem azFilterCont (d : AzSystem m R x) (g : AzTransfer) (a : H →L[ℂ] H) :
    Continuous (fun s => azFilter d (azTranslate g s) a) := by
  rw [continuous_iff_continuousAt]
  intro u
  let H0 := fun s t => ‖(azTranslate g s).w t - (azTranslate g u).w t‖
  have ht : Tendsto (fun s => ∫ t, H0 s t) (𝓝 u) (𝓝 (∫ t, H0 u t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g.w t‖ + ‖g.w t‖)
      _ _ (g.int.norm.add g.int.norm)
    · apply ae_of_all
      intro t
      have hc : Continuous (fun s => g.w t * azChar (-s) t) := by unfold azChar; fun_prop
      exact ((hc.sub continuous_const).norm).tendsto u
    · exact Eventually.of_forall fun s =>
        (((azTranslate g s).int.sub (azTranslate g u).int).norm).aestronglyMeasurable
    · apply Eventually.of_forall
      intro s
      apply ae_of_all
      intro t
      unfold H0
      rw [norm_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [azTranslateWeightNorm,azTranslateWeightNorm])
  have hz : (∫ t, H0 u t) = 0 := by simp [H0]
  rw [hz] at ht
  have hh := ht.mul_const ‖a‖
  rw [zero_mul] at hh
  rw [ContinuousAt]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => azFilterDiff d _ _ _) hh)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

theorem azSampleTriple {X Y : ℝ → H →L[ℂ] H} {Z : ℝ → ℝ}
    (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    {A B C : ℝ} (ha : ∀ t, ‖X t‖ ≤ A) (hb : ∀ t, ‖Y t‖ ≤ B) (hc : ∀ t, ‖Z t‖ ≤ C)
    {w : ℝ → ℝ} (hw : Integrable w) (hn : ∀ t, 0 ≤ w t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s c : K → ℝ), (∀ k, 0 ≤ c k) ∧
      (∀ y, |(∑ k, c k * azQForm y (X (s k))) -
        (∫ t, w t * azQForm y (X t))| ≤ ‖y‖^2 * ε) ∧
      (∀ y, |(∑ k, c k * azQForm y (Y (s k))) -
        (∫ t, w t * azQForm y (Y t))| ≤ ‖y‖^2 * ε) ∧
      |(∑ k, c k * Z (s k)) - (∫ t, w t * Z t)| ≤ ε := by
  let f := fun t => (X t,Y t,Z t)
  have h : Continuous f := hx.prodMk (hy.prodMk hz)
  have hf (t : ℝ) : ‖f t‖ ≤ max A (max B C) :=
    max_le_max (ha t) (max_le_max (hb t) (hc t))
  obtain ⟨K,hK,s,c,hc',ht⟩ := azSampleIntegral h hf hw hn hε
  refine ⟨K,hK,s,c,hc',?_,?_,?_⟩
  · intro y
    exact ht ((azQForm y).comp azTripleX) (‖y‖^2) (sq_nonneg _) (fun p =>
      (azQFormBound y (azTripleX p)).trans
        (mul_le_mul_of_nonneg_left (azTripleXBound _) (sq_nonneg _)))
  · intro y
    exact ht ((azQForm y).comp azTripleY) (‖y‖^2) (sq_nonneg _) (fun p =>
      (azQFormBound y (azTripleY p)).trans
        (mul_le_mul_of_nonneg_left (azTripleYBound _) (sq_nonneg _)))
  · have he := ht azTripleZ 1 zero_le_one azTripleZBound
    rw [one_mul] at he
    exact he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {ι : Type*} [Fintype ι]

def azColumnSq (A : ι → ℝ → H →L[ℂ] H) (s : ℝ) := ∑ i, star (A i s) * A i s
def azVectorSq (v : ι → ℝ → H) (s : ℝ) := ∑ i, ‖v i s‖^2

theorem azColumnSqCont {A : ι → ℝ → H →L[ℂ] H}
    (ha : ∀ i, Continuous (A i)) : Continuous (azColumnSq A) := by
  unfold azColumnSq
  exact continuous_finsetSum _ fun i _ => (ha i).star.mul (ha i)

theorem azVectorSqCont {v : ι → ℝ → H}
    (hv : ∀ i, Continuous (v i)) : Continuous (azVectorSq v) := by
  unfold azVectorSq
  exact continuous_finsetSum _ fun i _ => (hv i).norm.pow _

theorem azColumnSqBound {A : ι → ℝ → H →L[ℂ] H} {a : ι → ℝ}
    (ha : ∀ i t, ‖A i t‖ ≤ a i) (s : ℝ) : ‖azColumnSq A s‖ ≤ ∑ i, (a i)^2 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star,← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha i s) 2

theorem azVectorSqBound {v : ι → ℝ → H} {a : ι → ℝ}
    (ha : ∀ i t, ‖v i t‖ ≤ a i) (s : ℝ) : ‖azVectorSq v s‖ ≤ ∑ i, (a i)^2 := by
  unfold azVectorSq
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ha i s) 2

theorem azColumnSqValue (A : ι → ℝ → H →L[ℂ] H) (y : H) (s : ℝ) :
    azQForm y (azColumnSq A s) = ∑ i, ‖A i s y‖^2 := by
  simp only [azColumnSq,map_sum,azQFormApply]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

variable {ι : Type*} [Fintype ι]

theorem azSampleColumns {X Y : ι → ℝ → H →L[ℂ] H} {v : ι → ℝ → H}
    (hx : ∀ i, Continuous (X i)) (hy : ∀ i, Continuous (Y i)) (hv : ∀ i, Continuous (v i))
    {a b c : ι → ℝ} (ha : ∀ i t, ‖X i t‖ ≤ a i) (hb : ∀ i t, ‖Y i t‖ ≤ b i)
    (hc : ∀ i t, ‖v i t‖ ≤ c i)
    {w : ℝ → ℝ} (hw : Integrable w) (hn : ∀ t, 0 ≤ w t)
    {M : ℝ}
    (hX : ∀ y, (∫ t, w t * ∑ i, ‖X i t y‖^2) ≤ M * ‖y‖^2)
    (hY : ∀ y, (∫ t, w t * ∑ i, ‖Y i t y‖^2) ≤ M * ‖y‖^2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (s d : K → ℝ), (∀ k, 0 ≤ d k) ∧
      (∀ y, (∑ k, d k * ∑ i, ‖X i (s k) y‖^2) ≤ (M + ε) * ‖y‖^2) ∧
      (∀ y, (∑ k, d k * ∑ i, ‖Y i (s k) y‖^2) ≤ (M + ε) * ‖y‖^2) ∧
      (∫ t, w t * ∑ i, ‖v i t‖^2) ≤ (∑ k, d k * ∑ i, ‖v i (s k)‖^2) + ε := by
  obtain ⟨K,hK,s,d,hd,hP,hQ,hR⟩ := azSampleTriple (azColumnSqCont hx) (azColumnSqCont hy)
    (azVectorSqCont hv) (azColumnSqBound ha) (azColumnSqBound hb)
    (azVectorSqBound hc) hw hn hε
  simp only [azColumnSqValue,azVectorSq] at hP hQ hR
  refine ⟨K,hK,s,d,hd,?_,?_,?_⟩
  · intro y
    linarith [(abs_le.mp (hP y)).2,hX y]
  · intro y
    linarith [(abs_le.mp (hQ y)).2,hY y]
  · linarith [(abs_le.mp hR).1]

end PureSW
end
