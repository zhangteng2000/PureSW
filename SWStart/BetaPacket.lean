import SWStart.BetaBand
import SWStart.PacketSignal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable {h : BetaSource d e}

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

variable {k : AzTransfer} {W : ℝ → H}

theorem StandardModular.band_spin (d : StandardModular 𝓜 x)
    (hb : AzBand d.m I (a x)) (t : ℝ) : AzBand d.m I (d.spin t a x) := by
  rw [d.spin_apply]
  intro f hf
  rw [← mul_apply_eq_comp,← (d.m.comm d.dense_F t f).eq,mul_apply_eq_comp,hb f hf,map_zero]

theorem StandardModular.packet_zero (d : StandardModular 𝓜 x) (ha : a ∈ 𝓑)
    (hb : AzBand d.m (Metric.closedBall r q) (a x)) (t s : ℝ)
    {δ : ℝ} (hδ : 0<δ) (hs : q+δ < |s-r|) :
    azFilter d.freq_system (azTranslate (azNarrow δ hδ) s) (d.spin t a) = 0 := by
  apply d.freq_system.sep _ (azFilterMem d.freq_system _ (d.freq_system.stable t a ha))
  rw [azFilterAt]
  apply d.band_spin hb
  intro z hz hr
  rw [azLiftApply _ z hz]
  apply azFlatZero s le_rfl hδ
  intro he
  rw [Metric.mem_closedBall] at he hr
  rw [← Real.dist_eq] at hs
  exact hs.not_ge ((dist_triangle s _ r).trans (by rw [dist_comm s]; linarith))

theorem StandardModular.packet_band {h : BetaSource d e} (ha : a ∈ 𝓑)
    (hb : h.band p q a) (t : ℝ) (g : AzTransfer) :
    h.band p q (azFilter d.freq_system g (d.spin t a)) :=
  (hb.spin ha t).filter (d.freq_system.stable _ _ ha) _

end PureSW
end
