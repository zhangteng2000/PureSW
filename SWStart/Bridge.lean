import SWStart.Unitization
import SWStart.Local
import SWStart.RightAction

/-! The relation between Theorem 1.2 and Corollary 1.3, with the precise inputs to each reduction. -/
noncomputable section
open TopologicalSpace Set
open scoped ComplexStarModule
namespace PureSW
universe u

/-- The general theorem implies the common identity case. -/
theorem unital_of_main (hm : MainStatement.{u}) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  have ht := hm A B.toNonUnitalStarSubalgebra hB ((separates_insert_zero_iff B).mpr hsep) hs
  apply StarSubalgebra.toNonUnitalStarSubalgebra_injective
  exact ht

theorem local_of_main (hm : MainStatement.{u}) : LocalStatement.{u} :=
  local_of_unital (unital_of_main hm)

/-- Conversely, separability of B or A/B makes each right orbit separable.
    Apply the local criterion to the real and imaginary parts of each element. -/
theorem unital_of_local (hl : LocalStatement.{u}) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  have horb (a : A) : IsSeparable (rightOrbit B a) := by
    rcases hs with hb | hq
    · let _ : SeparableSpace B := hb
      let _ : SeparableSpace (unitary B) :=
        (IsSeparable.of_separableSpace (unitary B : Set B)).separableSpace
      exact isSeparable_range ((subspace B).continuous_mkQ.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)))
    · let _ : SeparableSpace (Q B) := hq
      exact IsSeparable.of_separableSpace _
  have hsa (a : A) (ha : IsSelfAdjoint a) : a ∈ B :=
    (hl A B hB hsep a ha).mpr (horb a)
  apply StarSubalgebra.eq_top_iff.mpr
  intro a
  have hr : (ℜ a : A) ∈ B := hsa _ (ℜ a).property
  have hi : (ℑ a : A) ∈ B := hsa _ (ℑ a).property
  have ha : (ℜ a : A) + Complex.I • (ℑ a : A) ∈ B := B.add_mem hr ((subspace B).smul_mem Complex.I hi)
  rw [realPart_add_I_smul_imaginaryPart] at ha
  exact ha

theorem main_iff_unital : MainStatement.{u} ↔ UnitalCase.{u} :=
  ⟨unital_of_main, main_of_unital⟩

theorem main_iff_local : MainStatement.{u} ↔ LocalStatement.{u} :=
  ⟨local_of_main, fun h => main_of_unital (unital_of_local h)⟩

/-- Reflection of pure-state separation in §5. The set D supplies countably many right actions.
    The algebra C satisfies the quotient distance identity and maps onto the quotient. -/
def TransferStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparatesOn (B : Set A) (pureStates A) →
    SeparableSpace (Q B) → ∀ D : Set (unitary B), D.Countable → DenseRightFamily B D →
    ∀ (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)], SeparableSpace C →
    (∀ v ∈ D, v.val.val ∈ C) → PreservesDistance B C → Function.Surjective (quotientMap B C) →
    SeparatesOn (inside B C : Set C) (pureStates C)

theorem reflects_of_transfer (ht : TransferStep.{u})
    {A : Type u} [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A)) (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hq : SeparableSpace (Q B)) : ReflectsSeparation B := by
  obtain ⟨D,hd,hf⟩ := countable_right_family B hB hq
  let s : Set A := (fun v : unitary B => v.val.val) '' D
  refine ⟨s, (hd.image _).isSeparable, ?_⟩
  intro C _ hc hs hdist hsur
  exact ht A B hB hsep hq D hd hf C hc (fun v hv => hs ⟨v,hv,rfl⟩) hdist hsur

/-- Deduce Theorem 1.2 given Proposition 4.2 and reflection of separation. -/
theorem main_of_core_and_transfer (core : SeparableCase.{u})
    (ht : TransferStep.{u}) : MainStatement.{u} :=
  main_of_core_and_reflection core (fun _ _ => reflects_of_transfer ht)

theorem local_of_core_and_transfer (core : SeparableCase.{u})
    (ht : TransferStep.{u}) : LocalStatement.{u} :=
  local_of_main (main_of_core_and_transfer core ht)

end PureSW
end
