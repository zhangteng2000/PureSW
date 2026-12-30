import SWStart.Reflection
import SWStart.Restriction
import SWStart.Blocks

/-! Reduce Proposition 4.2 to a representation space and a central block construction.
    This file proves the implication assuming these data. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v w

theorem contradiction_of_blocks {A : Type u} [CStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {X : Type w} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (B : StarSubalgebra ℂ A) (hsep : SeparatesOn (B : Set A) (pureStates A))
    (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H)
    (hc : ∀ a v, Continuous (fun z => σ z a v))
    (hfix : ∀ z w : X, ∀ b ∈ B, σ z b = σ w b)
    (hred : ∀ z, ¬ ScalarCommutant (σ z) (B : Set A))
    (hb : BlockConditions B σ e) : False := by
  obtain ⟨z,hz⟩ := scalar_point σ e hc (denseTests_of_blocks B σ e hfix hb)
  exact hred z (irreducible_restriction (σ z) B hsep hz)

/-- The construction in §§2–4 requires blocks only when B is a proper subalgebra.
    Both H and X lie in the same universe as A. -/
def BlockConstruction : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A →
    SeparatesOn (B : Set A) (pureStates A) → B ≠ ⊤ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H)
      (X : Type u) (_ : TopologicalSpace X) (_ : BaireSpace X) (_ : Nonempty X)
      (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H),
      ‖e‖ = 1 ∧ (∀ a v, Continuous (fun z => σ z a v)) ∧
      (∀ z w : X, ∀ b ∈ B, σ z b = σ w b) ∧
      (∀ z, ¬ ScalarCommutant (σ z) (B : Set A)) ∧ BlockConditions B σ e

theorem core_of_blocks (h : BlockConstruction.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  by_contra hn
  obtain ⟨H,_,_,_,_,X,_,_,_,σ,e,_,hc,hfix,hred,hb⟩ := h A B hB hA hsep hn
  exact contradiction_of_blocks B hsep σ e hc hfix hred hb

theorem main_of_blocks (h : BlockConstruction.{u}) : MainStatement.{u} :=
  main_of_core (core_of_blocks h)

theorem local_of_blocks (h : BlockConstruction.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_blocks h)

end PureSW
end
