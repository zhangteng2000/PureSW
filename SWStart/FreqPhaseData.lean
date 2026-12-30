import SWStart.FreqSymmetry

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
def freqBetaError (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (a : H →L[ℂ] H) (c : ℂ) (t : ℝ) : ℝ :=
  ‖d.spin t a (a x) - c • a (d.spin t a x)‖^2

theorem freqBetaError_neg (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (a : H →L[ℂ] H) (c : ℂ) (t : ℝ) :
    freqBetaError d a c (-t) = ‖a (d.spin t a x)-c • d.spin t a (a x)‖^2 := by
  have h₁ : d.m.U t (d.spin (-t) a (a x))=a (d.spin t a x) := by
    rw [d.spin_apply,StandardModular.spin,mul_apply_eq_comp,d.m.star_U,neg_neg,
      mul_apply_eq_comp,← mul_apply_eq_comp (d.m.U t),← d.m.star_U,
      (d.m.unitary t).2,one_apply_eq_self]
  have h₂ : d.m.U t (a (d.spin (-t) a x))=d.spin t a (a x) := by
    rw [d.spin_apply,StandardModular.spin,mul_apply_eq_comp,d.m.star_U,mul_apply_eq_comp]
  rw [freqBetaError,← unitary_preserves_norm (d.m.unitary t),map_sub,map_smul,h₁,h₂]

theorem freq_phase_bound {c : ℂ} (hc : ‖c‖=1) (y v : H) :
    ‖1-c^2‖^2 * ‖y‖^2 ≤ 2*(‖y-c • v‖^2 + ‖v-c • y‖^2) := by
  have he : (1-c^2) • y = (y-c • v) + c • (v-c • y) := by
    rw [sub_smul,one_smul,smul_sub,smul_smul,sq]
    abel
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (y-c • v) (c • (v-c • y))) 2
  rw [← he,norm_smul,mul_pow,norm_smul c,hc,one_mul] at hh
  exact hh.trans (by nlinarith only [sq_nonneg (‖y-c • v‖ - ‖v-c • y‖)])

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

/-- Finite nonnegative sums can be bounded under an integral without
an extra measurability hypothesis on each term. An undefined Bochner
integral contributes zero, so omitting those terms preserves the bound. -/
theorem freq_sum_integral_upper {I : Type*} [Fintype I] {w : I → ℝ}
    (hw : ∀ i, 0≤w i) {k : ℝ → ℝ} (hk : Integrable k) (hn : ∀ t, 0≤k t)
    (f : I → ℝ → ℝ) (hf : ∀ i t, 0≤ f i t) {C : ℝ}
    (hh : ∀ t, (∑ i, w i * f i t) ≤ C) :
    (∑ i, w i * ∫ t, k t * f i t) ≤ (∫ t, k t)*C := by
  classical
  let F (i : I) (t : ℝ) := w i * (k t * f i t)
  let G (i : I) : ℝ → ℝ := if Integrable (F i) then F i else 0
  have hi (i : I) : Integrable (G i) := by
    unfold G
    split
    · assumption
    · simp
  have he (i : I) : (∫ t, G i t)=w i * ∫ t, k t * f i t := by
    rw [← integral_const_mul]
    change (∫ t, G i t) = ∫ t, F i t
    unfold G
    split
    · rfl
    · rename_i h
      rw [integral_undef h]
      simp
  have hl (i : I) (t : ℝ) : G i t ≤ F i t := by
    unfold G
    split
    · exact le_rfl
    · exact mul_nonneg (hw i) (mul_nonneg (hn t) (hf i t))
  have h := integral_mono (integrable_finsetSum Finset.univ (fun i _ => hi i))
    (hk.mul_const C) (show ∀ t, (∑ i, G i t) ≤ k t*C from by
      intro t
      calc
        _ ≤ ∑ i, F i t := Finset.sum_le_sum (fun i _ => hl i t)
        _ = k t * ∑ i, w i * f i t := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          exact mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hh t) (hn t))
  rw [integral_finsetSum _ (fun i _ => hi i),integral_mul_const] at h
  simpa only [he] using h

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

def freqBetaProduct (h : BetaSource d e) (a : H →L[ℂ] H) (t v : ℝ) : ℝ :=
  ‖h.act v a (d.spin t a x)‖^2

theorem FreqSymmetric.product_integral {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {C : ℝ} {h : BetaSource d e}
    (hu : ∀ t v : ℝ, (∑ i, w i * freqBetaProduct h a (t+g i) v) ≤ 3*C/2)
    {k A : ℝ → ℝ} (hk : Integrable k) (hn : ∀ t, 0≤k t)
    (hA : Integrable A) (hp : ∀ v, 0≤A v) :
    (∑ i, w i * ∫ v, A v * ∫ t, k t * freqBetaProduct h a (t+g i) v) ≤
      (∫ v, A v)*((∫ t, k t)*(3*C/2)) := by
  apply freq_sum_integral_upper hw.nonneg hA hp
    (fun i v => ∫ t, k t * freqBetaProduct h a (t+g i) v)
  · exact fun i v => integral_nonneg (fun t => mul_nonneg (hn t) (sq_nonneg _))
  · intro v
    exact freq_sum_integral_upper hw.nonneg hk hn
      (fun i t => freqBetaProduct h a (t+g i) v) (fun i t => sq_nonneg _) (fun t => hu t v)

theorem FreqSymmetric.weighted_error {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {ε b : ℝ} (P Q : ℝ → ℝ)
    (h : ∀ u, P u ≤ ε + b*Q u) :
    (∑ i, w i * P (g i)) ≤ ε + b * ∑ i, w i * Q (g i) := by
  calc
    _ ≤ ∑ i, w i * (ε + b*Q (g i)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h _) (hw.nonneg i))
    _ = (∑ i, w i)*ε + b * ∑ i, w i * Q (g i) := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [hw.prob,one_mul]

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

/-- The time kernel k may be unnormalised. W controls the spectral transport
error and α controls both its total mass and the scalar phase error. -/
def FreqPhaseEstimate (h : BetaSource d e)
    (a : H →L[ℂ] H) (c : ℂ) (W : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ k : ℝ → ℝ, Integrable k ∧ (∀ t, 0≤k t) ∧
    (∀ t, k (-t)=k t) ∧ (0 < ∫ t, k t) ∧
    ∀ u, (∫ t, k t * freqBetaError d a c (t+u)) ≤
      (2*ε)*(∫ t, k t) +
      4*α*(∫ v, W v * (∫ t, k t * freqBetaProduct h a (t+u) v)) +
      4*α^2*(∫ t, k t * freqBetaProduct h a (t+u) 0)

theorem FreqSymmetric.weighted_pair {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {ε b c : ℝ} (P Q R : ℝ → ℝ)
    (h : ∀ u, P u ≤ ε + b*Q u + c*R u) :
    (∑ i, w i * P (g i)) ≤ ε + b * (∑ i, w i * Q (g i)) + c * (∑ i, w i * R (g i)) := by
  have hs := hw.weighted_error (ε:=ε) (b:=b) (fun u => P u-c*R u) Q
    (fun u => sub_le_iff_le_add.mpr (h u))
  simp only [mul_sub,Finset.sum_sub_distrib] at hs
  have he : (∑ i, w i * (c * R (g i))) = c * (∑ i, w i * R (g i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [he] at hs
  exact sub_le_iff_le_add.mp hs

end PureSW
end
