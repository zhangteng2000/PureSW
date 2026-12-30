import SWStart.FreqPhaseData
import SWStart.FejerEnergy
import SWStart.SpectralWindow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem FreqSymmetric.phase_pointwise {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {C : ℝ}
    (hl : ∀ t : ℝ, C/2 ≤ ∑ i, w i * ‖d.spin (t+g i) a (a x)‖^2)
    {c : ℂ} (hc : ‖c‖=1) (t : ℝ) :
    ‖1-c^2‖^2*(C/2) ≤
      2*((∑ i, w i * freqBetaError d a c (t+g i)) +
        (∑ i, w i * freqBetaError d a c (-t+g i))) := by
  apply (mul_le_mul_of_nonneg_left (hl t) (sq_nonneg _)).trans
  rw [hw.flip (fun u => freqBetaError d a c (-t+u)),Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show -t + -g i = -(t+g i) by ring,freqBetaError_neg,freqBetaError]
  have hh := mul_le_mul_of_nonneg_left
    (freq_phase_bound hc (d.spin (t+g i) a (a x)) (a (d.spin (t+g i) a x))) (hw.nonneg i)
  linarith only [hh]

open MeasureTheory

theorem freqBetaError_int (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (a : H →L[ℂ] H) (c : ℂ) {k : ℝ → ℝ} (hk : Integrable k)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => k t * freqBetaError d a c (f t)) := by
  have hs (y : H) : Continuous (fun t => d.spin t a y) := by
    simp only [StandardModular.spin,mul_apply_eq_comp,d.m.star_U]
    exact azMovingCont d.m d.dense_F (a.continuous.comp ((d.m.U_cont d.dense_F y).comp continuous_neg))
  have ht : Continuous (fun t => freqBetaError d a c (f t)) := by
    unfold freqBetaError
    exact (((hs _).comp hf).sub (continuous_const.smul
      (a.continuous.comp ((hs _).comp hf)))).norm.pow 2
  have hn (t : ℝ) : ‖d.spin t a‖=‖a‖ := by
    rw [StandardModular.spin,CStarRing.norm_mul_mem_unitary _ (star_unitary_mem (d.m.unitary _)),
      CStarRing.norm_mem_unitary_mul _ (d.m.unitary _)]
  let L := (‖a‖*‖a x‖ + ‖c‖*(‖a‖*‖a x‖))^2
  have hL (t : ℝ) : ‖freqBetaError d a c t‖ ≤ L := by
    rw [freqBetaError,Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    apply add_le_add
    · exact ((d.spin t a).le_opNorm _).trans_eq (by rw [hn])
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (a.le_opNorm _).trans_eq
      rw [d.spin_apply,unitary_preserves_norm (d.m.unitary _)]
  exact hk.smul_bdd L ht.aestronglyMeasurable (ae_of_all _ (fun t => hL (f t)))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
open MeasureTheory

theorem FreqSymmetric.phase_integral {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {C : ℝ}
    (hl : ∀ t : ℝ, C/2 ≤ ∑ i, w i * ‖d.spin (t+g i) a (a x)‖^2)
    {c : ℂ} (hc : ‖c‖=1) {k : ℝ → ℝ} (hk : Integrable k) (hn : ∀ t, 0≤k t)
    (hev : ∀ t, k (-t)=k t) :
    (∫ t, k t)*(‖1-c^2‖^2*(C/2)) ≤
      4 * ∑ i, w i * ∫ t, k t * freqBetaError d a c (t+g i) := by
  let P (u : ℝ) := ∑ i, w i * freqBetaError d a c (u+g i)
  let R (i : I) (u : ℝ) := w i * (k u * freqBetaError d a c (u+g i))
  have hR (i : I) : Integrable (R i) :=
    (freqBetaError_int d a c hk (f:=fun u => u+g i) (by fun_prop)).const_mul _
  have he (t : ℝ) : k t * P t = ∑ i, R i t := by
    unfold P R
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  have h₁ : Integrable (fun t => k t*P t) := by
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => hR i)
  have h₂ : Integrable (fun t => k t*P (-t)) := by
    let U (i : I) (t : ℝ) := w i * (k t * freqBetaError d a c (-t+g i))
    have hU (i : I) : Integrable (U i) :=
      (freqBetaError_int d a c hk (f:=fun t => -t+g i) (by fun_prop)).const_mul _
    have hu (t : ℝ) : k t * P (-t) = ∑ i, U i t := by
      unfold P U
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    simp_rw [hu]
    exact integrable_finsetSum _ (fun i _ => hU i)
  have hh : (∫ t, k t * P (-t)) = ∫ t, k t * P t := by
    simpa only [hev] using azReverseInt h₁
  have hm : (∫ t, k t * P t) = ∑ i, w i * ∫ t, k t * freqBetaError d a c (t+g i) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hR i)]
    simp only [R,integral_const_mul]
  have hp := integral_mono (hk.mul_const (‖1-c^2‖^2*(C/2))) ((h₁.add h₂).const_mul (2:ℝ))
    (show ∀ t, k t * (‖1-c^2‖^2*(C/2)) ≤ 2*(k t * P t + k t * P (-t)) from by
      intro t
      have hp : ‖1-c^2‖^2*(C/2) ≤ 2*(P t+P (-t)) := hw.phase_pointwise hl hc t
      linarith only [mul_le_mul_of_nonneg_left hp (hn t)])
  rw [integral_mul_const,integral_const_mul] at hp
  change (∫ t, k t)*(‖1-c^2‖^2*(C/2)) ≤
    2*(∫ t, k t*P t+k t*P (-t)) at hp
  rw [integral_add h₁ h₂,hh,hm] at hp
  exact hp.trans_eq (by ring)

end PureSW
end
