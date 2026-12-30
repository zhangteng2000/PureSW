import SWStart.FreqPhase
import SWStart.FreqJointGeometry

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_lattice_of_error
    (h : ∀ δ : ℝ, 0<δ → ∃ α : ℝ, 0≤α ∧ α≤δ ∧ ‖1-(azChar t (-s))^2‖^2 ≤ 24*α^2) :
    FreqLattice s t := by
  have he : (azChar t (-s))^2=1 := by
    by_contra hne
    let K := ‖1-(azChar t (-s))^2‖^2
    have hK : 0<K := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (Ne.symm hne)))
    obtain ⟨α,hα,hδ,hh⟩ := h (Real.sqrt (K/48)) (by positivity)
    have ht := pow_le_pow_left₀ hα hδ 2
    rw [Real.sq_sqrt (by positivity)] at ht
    change K ≤ 24*α^2 at hh
    linarith
  rw [sq,azCharAdd,azChar,Complex.exp_eq_one_iff] at he
  obtain ⟨n,hn⟩ := he
  have ht := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at ht
  refine ⟨-n,?_⟩
  rw [Int.cast_neg]
  linarith only [ht]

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

theorem FreqSymmetric.phase_bound {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) {C ε α : ℝ} {h : BetaSource d e} (hC : 0<C)
    (hl : ∀ t : ℝ, C/2 ≤ ∑ i, w i * ‖d.spin (t+g i) a (a x)‖^2)
    (hu : ∀ t v : ℝ, (∑ i, w i * freqBetaProduct h a (t+g i) v) ≤ 3*C/2)
    {c : ℂ} (hc : ‖c‖=1)
    {k W : ℝ → ℝ} (hk : Integrable k) (hn : ∀ t, 0≤k t)
    (hev : ∀ t, k (-t)=k t) (hm : 0 < ∫ t, k t)
    (hW : Integrable W) (hp : ∀ v, 0≤W v) (hWα : (∫ v, W v) ≤ α)
    (he : ∀ u, (∫ t, k t * freqBetaError d a c (t+u)) ≤
      (2*ε)*(∫ t, k t) +
      4*α*(∫ v, W v * (∫ t, k t * freqBetaProduct h a (t+u) v)) +
      4*α^2*(∫ t, k t * freqBetaProduct h a (t+u) 0)) :
    ‖1-c^2‖^2*(C/2) ≤ 8*ε+48*α^2*C := by
  have hα : 0≤α := (integral_nonneg hp).trans hWα
  have h₁ := hw.phase_integral hl hc hk hn hev
  have h₂ := hw.product_integral hu hk hn hW hp
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hWα (mul_nonneg hm.le (by positivity)))
  have h₀ := freq_sum_integral_upper hw.nonneg hk hn
    (fun i t => freqBetaProduct h a (t+g i) 0) (fun i t => sq_nonneg _) (fun t => hu t 0)
  have h₃ := hw.weighted_pair
    (fun u => ∫ t, k t * freqBetaError d a c (t+u))
    (fun u => ∫ v, W v * ∫ t, k t * freqBetaProduct h a (t+u) v)
    (fun u => ∫ t, k t * freqBetaProduct h a (t+u) 0) he
  have h₄ := h₃.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂' (show 0≤4*α by positivity)))
    (mul_le_mul_of_nonneg_left h₀ (show 0≤4*α^2 by positivity)))
  have h₅ : (∫ t, k t)*(‖1-c^2‖^2*(C/2)) ≤ (∫ t, k t)*(8*ε+48*α^2*C) := by
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ)≤4 by norm_num)).trans_eq
    ring
  by_contra! hh
  exact h₅.not_gt (mul_lt_mul_of_pos_left hh hm)

/-- The centre mass is cancelled after the error tolerance has been chosen
for the fixed nonzero operator. -/
theorem BetaSource.freq_phase (h : BetaSource d e) (ha : a ∈ freqB S x) (hne : a≠0)
    {c : ℂ} (hc : ‖c‖=1) {W : ℝ → ℝ} {α : ℝ}
    (hW : Integrable W) (hp : ∀ v, 0≤W v) (hWα : (∫ v, W v) ≤ α)
    (he : FreqPhaseEstimate h a c W α) :
    ‖1-c^2‖^2 ≤ 96*α^2 := by
  obtain ⟨C,hC,I,hI,w,g,hw,hl,hu⟩ := h.freq_symmetric ha hne
  by_contra! hh
  let ε := (‖1-c^2‖^2 - 96*α^2)*C/32
  have hpos := mul_pos (sub_pos.mpr hh) hC
  have hε : 0<ε := div_pos hpos (by norm_num)
  obtain ⟨k,hk,hn,hev,hm,herr⟩ := he ε hε
  have ht := hw.phase_bound (h:=h) (a:=a) (ε:=ε) hC (fun t => (hl t).1)
    (fun t v => (hu t v).2) hc hk hn hev hm hW hp hWα herr
  unfold ε at ht
  linarith only [ht,hpos]

open MeasureTheory

/-- A varying nonzero element is enough, with no uniform norm or mass. -/
theorem BetaSource.freq_lattice (h : BetaSource d e)
    (hh : ∀ δ : ℝ, 0<δ → ∃ a ∈ freqB S x, a≠0 ∧
      ∃ W : ℝ → ℝ, Integrable W ∧ (∀ v, 0≤W v) ∧
        ∃ α : ℝ, (∫ v, W v)≤α ∧ α≤δ ∧ FreqPhaseEstimate h a (azChar t (-s)) W α) :
    FreqLattice s t := by
  apply freq_lattice_of_error
  intro δ hδ
  obtain ⟨a,ha,hn,W,hW,hp,α,hWα,hα,hE⟩ := hh (δ/2) (half_pos hδ)
  have hα' : 0≤α := (integral_nonneg hp).trans hWα
  refine ⟨2*α,by positivity,by linarith,?_⟩
  have h₀ := h.freq_phase ha hn (azCharNorm _ _) hW hp hWα hE
  exact h₀.trans_eq (by ring)

end PureSW
end
