import SWStart.BetaSample
import SWStart.SampleResponse

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

open MeasureTheory

/-- The Fejér window and every translation of the input share a single
frequency tolerance. Only the sampled moving row bound is supplied. -/
theorem BetaSource.rad_fejer (h : BetaSource d e) (ha : a ∈ 𝓑)
    (L C : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ ρ →
      ∀ A ∈ 𝓑, e*A=A → ‖A‖^2+1 ≤ L →
      let g := azNarrow δ hδ
      let Y := fun s => azFilter d.freq_system (azTranslate g s) A
      BetaMovingRow h Y L C → ∀ r : ℝ, 0 < r →
        (∫ s, azFejer r s * ‖(Y s*a - h.act (-s) a*Y s) x‖^2) / azWindowVol g ≤ ε := by
  let D := max 0 (max L C)
  have hL : L ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ,hρ,ht⟩ := h.rad_sample_weighted ha (show 0 ≤ D from le_max_left _ _) (half_pos hε)
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ' A hA hs hn g Y hm r hr
  have hY : Continuous Y := azFilterCont _ _ _
  have hYb (s : ℝ) : ‖Y s‖ ≤ (∫ t, ‖g.w t‖) * ‖A‖ := by
    simpa only [azTranslateNorm] using azFilterNorm d.freq_system (azTranslate g s) A
  obtain ⟨B,hB⟩ := h.rad_response_bound ha hYb
  obtain ⟨J,hJ,s,q,hq,h₁,h₂,h₃⟩ := azSampleNormalized d.freq_system (azNarrowRegular hδ)
    (azNarrowVolPos hδ) A (h.rad_response_cont ha hY) hB hr (half_pos hε)
  have hrow := hm J s q hq (fun z => (h₂ z).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _)))
  have hsmall := ht δ hδ hδ' J s q (fun i => Y (s i)) hq
    (fun i => azFilterMem d.freq_system _ hA)
    (fun i => h.central.freq_proj.filter h.unit d hs _)
    (fun i => azNarrowBand d.freq_system hδ A (s i))
    (fun z => (h₁ z).trans (mul_le_mul_of_nonneg_right (hn.trans hL) (sq_nonneg _)))
    (fun z => (hrow z).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)))
  exact h₃.trans ((add_le_add hsmall.le le_rfl).trans_eq (add_halves ε))
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

open MeasureTheory

theorem StandardModular.rad_spin_norm (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (t : ℝ) (a : H →L[ℂ] H) : ‖d.spin t a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [StandardModular.spin,d.m.star_U,mul_apply_eq_comp,mul_apply_eq_comp,
    unitary_preserves_norm (d.m.unitary _)]
  exact (a.le_opNorm _).trans_eq (by rw [unitary_preserves_norm (d.m.unitary _)])

theorem BetaSource.rad_fejer_spin (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hb : b ∈ 𝓑) (hs : e*b=b) (C : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ ρ → ∀ t : ℝ,
      let g := azNarrow δ hδ
      let Y := fun s => azFilter d.freq_system (azTranslate g s) (d.spin t b)
      BetaMovingRow h Y (‖b‖^2+1) C → ∀ r : ℝ, 0 < r →
        (∫ s, azFejer r s * ‖(Y s*a - h.act (-s) a*Y s) x‖^2) / azWindowVol g ≤ ε := by
  obtain ⟨ρ,hρ,ht⟩ := h.rad_fejer ha (‖b‖^2+1) C hε
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ' t
  have he : e*d.spin t b = d.spin t b := by
    rw [← h.spin_e t,← d.spin_mul,hs]
  exact ht δ hδ hδ' (d.spin t b) (d.stable_conjugate t _ hb) he
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (d.rad_spin_norm t b) 2) le_rfl)
end PureSW
end
