import SWStart.BetaBound
import SWStart.FreqQuantization
import SWStart.BetaIdentity
import SWStart.PacketLower
import SWStart.Expectation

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

theorem BetaSource.phase (h : BetaSource d e) : BetaPhase h := by
  intro r p hj
  apply h.freq_lattice
  intro α hα
  let M := |r|+2
  have hm : 0≤M := by unfold M; positivity
  obtain ⟨q,hq,hq',hw,hc⟩ := beta_phase_width r p M hm hα
  obtain ⟨a,ha,hea,hne,ha',hb⟩ := hj q hq
  exact ⟨a,ha,hne,azEnvelopeErr M q,azEnvelopeErrInt hm hq,azEnvelopeErrPos hm hq hq',
    α,hw,le_rfl,h.phase_estimate ha hea ha' hb hq hq' le_rfl hw hc⟩

theorem BetaSource.eliminate (h : BetaSource d e) (hn : FreqNonabelian (freqB S x) e) : e=0 :=
  h.exclude (azPacketLower d) hn (h.fixed_of_phase h.phase)

end PureSW
end
