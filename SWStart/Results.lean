import SWStart.BetaConclusion
import SWStart.Obstruction

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u

/-- The stable algebra of a standard form is abelian. -/
theorem stable_abelian : StableAbelian.{u} := by
  apply stable_of_beta_exclusion
  intro K h₁ h₂ h₃ h₄ T y d e h hn
  exact h.eliminate hn

/-- The general no-trace branch, without a further factor-type assumption. -/
theorem no_trace_step : NoTraceStep.{u} :=
  no_trace_of_stable_abelian stable_abelian

/-- Proposition 4.2 in the unital, separable case. -/
theorem proposition_4_2 : SeparableCase.{u} :=
  core_after_large no_trace_step

/-- Theorem 1.2 for possibly nonunital C*-algebras. -/
theorem theorem_1_2 : MainStatement.{u} :=
  main_of_core proposition_4_2

/-- Corollary 1.3, in terms of the right unitary orbit in the quotient. -/
theorem corollary_1_3 : LocalStatement.{u} :=
  local_of_core proposition_4_2

end PureSW
end
