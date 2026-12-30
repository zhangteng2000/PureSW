import SWStart.ShiftDensity

/-! An existence statement for proper factor restrictions and its consequences. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u

/-- The remaining hypothesis does not require a product-type diagonal decomposition. -/
def ExtensionStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A → SeparatesOn (B : Set A) (pureStates A) →
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (σ : Rep A K) (x : K),
    ‖x‖ = 1 → ProperRestriction B σ → FactorImage (B.map σ) → Nontrivial (Xset B σ) →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (τ : Rep A H) (e : H),
      ‖e‖ = 1 ∧ ShiftModel τ ∧ DisjointSupply B τ ∧ AbelianFlat τ

theorem core_of_extension_step (h : ExtensionStep.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  by_contra hn
  obtain ⟨K,_,_,_,_,σ,x,hx,hp,hc,ht⟩ := proper_factor B hsep hn
  obtain ⟨H,_,_,_,_,τ,e,he,hm,hs,hf⟩ := h A B hB hA hsep K σ x hx hp hc ht
  exact contradiction_of_shift B τ hsep hm hs hf he

theorem main_of_extension_step (h : ExtensionStep.{u}) : MainStatement.{u} :=
  main_of_core (core_of_extension_step h)

theorem local_of_extension_step (h : ExtensionStep.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_extension_step h)

end PureSW
end