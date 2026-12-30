import SWStart.VectorRealization

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u
variable (R : StarSubalgebra ℂ (H →L[ℂ] H))

/-- Represent a normal state by a vector in a countable Hilbert direct sum without choosing a realization in the original space. -/
def NormalDiagonal : Prop :=
  ∃ D : StarSubalgebra ℂ (H →L[ℂ] H), D ≤ R ∧ (∀ d ∈ D, ∀ e ∈ D, Commute d e) ∧
    (∀ p ∈ R, (∀ d ∈ D, Commute p d) → p ∈ D) ∧
    ∃ y : Copies H, ‖y‖ = 1 ∧ ∀ d ∈ D, ∀ T ∈ R,
      ⟪y,repeatOp (d*T) y⟫_ℂ = ⟪y,repeatOp (T*d) y⟫_ℂ

theorem realize_diagonal {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : SeparatingUnit (commutantAlgebra C)) (hd : NormalDiagonal (commutantAlgebra C)) :
    HasCentralizedMASA (commutantAlgebra C) := by
  obtain ⟨D,hD,ha,hm,y,hy,hc⟩ := hd
  obtain ⟨x,hx,he⟩ := realize_amplified h y
  refine ⟨x,hx.trans hy,D,hD,ha,hm,fun d hd T ht => ?_⟩
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp T,
    he _ ((commutantAlgebra C).mul_mem (hD hd) ht),
    he _ ((commutantAlgebra C).mul_mem ht (hD hd) )]
  exact hc d hd T ht

/-- We use only the bimodule property and range of the conditional expectation and normality of one composite state. -/
theorem diagonal_of_expectation {D : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hd : D ≤ R) (ha : ∀ d ∈ D, ∀ e ∈ D, Commute d e)
    (hm : ∀ p ∈ R, (∀ d ∈ D, Commute p d) → p ∈ D)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (he : ∀ T ∈ R, E T ∈ D)
    (hl : ∀ d ∈ D, ∀ T ∈ R, E (d*T) = d*E T)
    (hr : ∀ d ∈ D, ∀ T ∈ R, E (T*d) = E T*d)
    (x : H) {y : Copies H} (hy : ‖y‖ = 1)
    (hφ : ∀ T ∈ R, ⟪y,repeatOp T y⟫_ℂ = ⟪x,E T x⟫_ℂ) :
    NormalDiagonal R := by
  refine ⟨D,hd,ha,hm,y,hy,fun d h T ht => ?_⟩
  rw [hφ _ (R.mul_mem (hd h) ht),hφ _ (R.mul_mem ht (hd h)),
    hl d h T ht,hr d h T ht,(ha d h _ (he T ht)).eq]

/-- The structural statement about factors needed for this argument involves only a concrete factor and a normal state. -/
def NormalDiagonalStep : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (C : StarSubalgebra ℂ (K →L[ℂ] K)),
    FactorImage (commutantAlgebra C) → SeparatingUnit (commutantAlgebra C) →
      NormalDiagonal (commutantAlgebra C)

theorem separating_of_normal (h : NormalDiagonalStep.{u}) : SeparatingFactorMASA.{u} := by
  intro K _ _ _ _ C hf hs
  exact realize_diagonal hs (h K C hf hs)

theorem no_trace_of_normal (h : NormalDiagonalStep.{u}) : NoTraceStep.{u} :=
  no_trace_of_masa (separating_of_normal h)

theorem core_of_normal (h : NormalDiagonalStep.{u}) : SeparableCase.{u} :=
  core_after_large (no_trace_of_normal h)

theorem main_of_normal (h : NormalDiagonalStep.{u}) : MainStatement.{u} :=
  main_after_large (no_trace_of_normal h)

end PureSW
end