import SWStart.StableAlgebra

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite averages of first components of near-fixing unitary pairs,
tested in the strong operator topology. -/
def RadMixLimit (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    (a b : H →L[ℂ] H) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset H), ∃ (K : Type) (_ : Fintype K)
    (u : K → PairOps H) (w : K → ℝ),
    (∀ i, goodPair R (u i)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, dist (actionPair x (u i)) x < ε) ∧
    ∀ y ∈ F, ‖(∑ i, w i • ((u i).1 * a * star (u i).1)) y - b y‖ ≤ ε
end PureSW
end
