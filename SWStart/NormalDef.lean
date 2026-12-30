import SWStart.ModConj

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak operator convergence along an arbitrary filter. -/
def RadWOT {α : Type*} (l : Filter α) (v : α → H →L[ℂ] H) (a : H →L[ℂ] H) : Prop :=
  ∀ y z : H, Tendsto (fun n => ⟪z,v n y⟫_ℂ) l (𝓝 ⟪z,a y⟫_ℂ)

/-- An approximate frequency sequence normalized on a central summand. -/
structure RadNormal (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H)
    (x : H) (e : H →L[ℂ] H) (r K : ℝ) (v : ℕ → H →L[ℂ] H) : Prop where
  mem : ∀ n, v n ∈ B
  support : ∀ n, e * v n = v n
  bound : ∀ n, ‖v n‖ ≤ K
  freq : Tendsto (fun n => ‖v n x - r • j.J (star (v n) x)‖) atTop (𝓝 0)
  col : RadWOT atTop (fun n => star (v n) * v n) e
  row : RadWOT atTop (fun n => v n * star (v n)) ((r^2)⁻¹ • e)
end PureSW
end
