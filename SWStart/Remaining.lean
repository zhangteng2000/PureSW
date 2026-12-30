import SWStart.ExtensionStep
import SWStart.CopiesDisjoint
import SWStart.SlotShift
import SWStart.Diffuse

/-! The concrete countable direct sum satisfies the shift condition by construction. Here are the two remaining mathematical hypotheses. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem copies_obstruction [SeparableSpace A] [SeparableSpace H]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) {σ ρ : Rep A H}
    (hs : DisjointSupply B σ) (he : ExtendsOn B σ ρ)
    {e : H} (hx : ‖e‖ = 1) : ¬ AbelianFlat (copiesRep ρ) := by
  let _ : SeparableSpace (Copies H) := copies_separable
  have hunit : ‖slot 0 e‖ = 1 := ((slot 0).norm_map e).trans hx
  exact fun hf => contradiction_of_shift B _ hsep (copies_shift_model ρ)
    (copies_supply B hs he) hf hunit

/-- For a fixed amplified restriction we need both a family of disjoint extensions and a representation that becomes flat after amplification.
    These need not come from the same extension. -/
def RemainingStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A → SeparatesOn (B : Set A) (pureStates A) →
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (σ : Rep A K) (x : K),
    ‖x‖ = 1 → ProperRestriction B σ → FactorImage (B.map σ) → DiffuseImage (B.map σ) →
    Nontrivial (Xset B σ) →
    DisjointSupply B (copiesRep σ) ∧
      ∃ ρ : Rep A (Copies K), ExtendsOn B (copiesRep σ) ρ ∧ AbelianFlat (copiesRep ρ)

theorem core_of_remaining_step (h : RemainingStep.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  by_contra hn
  obtain ⟨K,_,_,_,_,σ,x,hx,hp,hc,hd,ht⟩ := proper_diffuse_factor B hsep hn
  let _ : SeparableSpace (Copies K) := copies_separable
  obtain ⟨hs,ρ,he,hf⟩ := h A B hB hA hsep K σ x hx hp hc hd ht
  exact copies_obstruction B hsep hs he (((slot 0).norm_map x).trans hx) hf

theorem main_of_remaining_step (h : RemainingStep.{u}) : MainStatement.{u} :=
  main_of_core (core_of_remaining_step h)

theorem local_of_remaining_step (h : RemainingStep.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_remaining_step h)

end PureSW
end