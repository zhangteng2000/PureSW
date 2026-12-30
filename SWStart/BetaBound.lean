import SWStart.BetaError
import SWStart.BetaSplit
import SWStart.BetaFejer

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory
variable {S : Set (H →L[ℂ] H)} {x : H} {a e : H →L[ℂ] H} {r s p q L : ℝ}
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {h : BetaSource d e}
  {k : AzTransfer}

variable {α ε M δ : ℝ} {c : ℂ}

theorem BetaSource.packet_estimate (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (hb : h.band p q a) (hk : AzWindowRegular k) (hV : 0<azWindowVol k)
    (g : ℝ) (hM : 0≤M) (hq : 0<q) (hq' : q≤1)
    (hzero : ∀ t, M < |t| → betaPacket d a k g t = 0)
    (hα : (∫ t, azEnvelopeErr M q t) ≤ α)
    (hc : ∀ t, ‖azChar p (-t)-c‖ ≤ α ∨ betaPacket d a k g t = 0)
    (hsmall : ∀ s : ℝ, 0<s →
      (∫ t, azFejer s t * ‖(betaPacket d a k g t*a -
        h.act (-t) a*betaPacket d a k g t) x‖^2) / azWindowVol k ≤ ε) :
    (∫ t, ‖k.w t‖^2 * freqBetaError d a c (t+g)) ≤
      2*ε*(∫ t, ‖k.w t‖^2) +
      4*α*(∫ v, azEnvelopeErr M q v * ∫ t, ‖k.w t‖^2 * freqBetaProduct h a (t+g) v) +
      4*α^2*(∫ t, ‖k.w t‖^2 * freqBetaProduct h a (t+g) 0) := by
  apply le_of_tendsto (beta_energy_error d a hk g c)
  obtain ⟨B,hB⟩ := betaPacket_bdd d a k g
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0<s := hs
  have ht := h.moving_phase_error ha hb hk g hM hq hq' hs' hzero hα
  have hu := beta_energy_product h a hk g 0 hs'
  rw [h.at_zero ha] at hu
  exact (h.energy_split ha (betaPacket_cont d a k g) hB hc hs').trans
    (beta_phase_arith hV (hsmall s hs') ht hu)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory
variable {S : Set (H →L[ℂ] H)} {x : H} {a e : H →L[ℂ] H} {r s p q L : ℝ}
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {h : BetaSource d e}
  {k : AzTransfer}

variable {α ε M δ : ℝ} {c : ℂ}

theorem BetaSource.phase_estimate (h : BetaSource d e) (ha : a ∈ (freqB S x))
    (hea : e*a=a) (ha' : AzBand d.m (Metric.closedBall r q) (a x))
    (hb : h.band p q a) (hq : 0<q) (hq' : q≤1) (hM : |r|+2 ≤ M)
    (hα : (∫ t, azEnvelopeErr M q t) ≤ α)
    (hc : ∀ t, |t-r| ≤ 2*q → ‖azChar p (-t)-c‖ ≤ α) :
    FreqPhaseEstimate h a c (azEnvelopeErr M q) α := by
  intro ε hε
  let C := (Real.exp M)^2 * ((azEnvelopeMass M)^2 * (‖a‖^2+1))
  obtain ⟨ρ,hρ,hr⟩ := h.rad_fejer_spin ha ha hea C hε
  let δ := min q ρ
  have hδ : 0<δ := lt_min hq hρ
  have hδ' : δ ≤ 1 := (min_le_left q ρ).trans hq'
  let k := azNarrow δ hδ
  have hk := azNarrowRegular hδ
  have hV := azNarrowVolPos hδ
  refine ⟨fun t => ‖k.w t‖^2,azWindowVolInt hk,fun _ => sq_nonneg _,beta_narrow_even hδ,hV,?_⟩
  intro g
  have hm := h.moving_spin ha ha' hb hq hq' hM hδ hδ' g
  have hs := hr δ hδ (min_le_right _ _) g hm
  refine h.packet_estimate ha hb hk hV g (le_trans (by positivity) hM) hq hq' ?_ hα ?_ hs
  · exact fun t ht => d.packet_zero ha ha' g t hδ (beta_distance hM hq' hδ' ht)
  intro t
  by_cases ht : |t-r| ≤ 2*q
  · exact Or.inl (hc _ ht)
  exact Or.inr (d.packet_zero ha ha' g t hδ (by linarith [show δ≤q from min_le_left _ _]))

end PureSW
end
