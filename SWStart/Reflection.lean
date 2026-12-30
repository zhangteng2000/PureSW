import SWStart.Bridge
import SWStart.Norming
import SWStart.Vectors

/-! An alternative proof of Lemma 5.1 strengthens the distance identity to simultaneous approximation.
    This proves reflection of separation and reduces Theorem 1.2 to Proposition 4.2. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

theorem selects_of_distinct (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]
    {F G : A →L[ℂ] ℂ} (hf : restrictState C F ∈ pureStates C)
    (hg : restrictState C G ∈ pureStates C)
    (hne : restrictState C F ≠ restrictState C G) : Selects F G C := by
  intro ε hε
  obtain ⟨c,h1,h2⟩ := pure_selector hf hg hne ε hε
  exact ⟨c,c.property,h1,h2⟩

/-- Two-point distances, the covering property and a countable family of right actions preserve separation. -/
theorem pair_separates (B C : StarSubalgebra ℂ A) [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {D : Set (unitary B)} (hd : DenseRightFamily B D) (hinc : ∀ r ∈ D, r.val.val ∈ C)
    (hp : PairDistance B C) (hcover : ∀ a : A, ∃ c : C, a - (c : A) ∈ B) :
    SeparatesOn (inside B C : Set C) (pureStates C) := by
  intro f g hf hg he
  obtain ⟨F,G,hF,hG,hf',hg',he'⟩ := pair_state_extension B C hp hf.1 hg.1 he
  have h1 : restrictState C F = f := ContinuousLinearMap.ext hf'
  have h2 : restrictState C G = g := ContinuousLinearMap.ext hg'
  subst f g
  by_contra hne
  have hFp := pure_of_right_family B C hd hinc hcover hF hG hf he'
    (selects_of_distinct C hf hg hne)
  have hGp := pure_of_right_family B C hd hinc hcover hG hF hg (fun b hb => (he' b hb).symm)
    (selects_of_distinct C hg hf (Ne.symm hne))
  exact hne (congrArg (restrictState C) (hsep hFp hGp he'))

/-- Lemma 5.1 gives separation and a surjective isometry for any prescribed separable seed. -/
theorem reflection (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hq : SeparableSpace (Q B))
    (s : Set A) (hs : IsSeparable s) :
    ∃ (C : StarSubalgebra ℂ A) (_ : IsClosed (C : Set A)), SeparableSpace C ∧
      s ⊆ (C : Set A) ∧ PreservesDistance B C ∧ Function.Surjective (quotientMap B C) ∧
      SeparatesOn (inside B C : Set C) (pureStates C) := by
  let _ : IsClosed (B : Set A) := hB
  obtain ⟨D,hDc,hD⟩ := countable_right_family B hB hq
  let t : Set A := (fun v : unitary B => v.val.val) '' D
  obtain ⟨C₀,h0,h0s,hsub,_,hsur⟩ :=
    quotient_hull B hB hq (s ∪ t) (hs.union (hDc.image _).isSeparable)
  let _ : SeparableSpace C₀ := h0s
  obtain ⟨C,hc,hcs,hi,hp⟩ := pair_hull B (C₀ : Set A) (IsSeparable.of_subtype _)
  let _ : IsClosed (C : Set A) := hc
  have hcov (a : A) : ∃ c : C, a - (c : A) ∈ B := by
    obtain ⟨x,hx⟩ := cover_of_quotientMap B C₀ hsur a
    exact ⟨⟨x,hi x.property⟩,hx⟩
  have hsur' : Function.Surjective (quotientMap B C) := by
    intro z
    obtain ⟨q,rfl⟩ := hsur z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (subspace (inside B C₀)) q
    exact ⟨(subspace (inside B C)).mkQ ⟨x,hi x.property⟩,rfl⟩
  exact ⟨C,hc,hcs,fun _ hx => hi (hsub (Or.inl hx)),pair_preserves B C hp,hsur',
    pair_separates B C hsep hD (fun r hr => hi (hsub (Or.inr ⟨r,hr,rfl⟩))) hp hcov⟩

theorem unital_of_core (core : SeparableCase.{u}) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  rcases hs with hb | hq
  · exact eq_top_of_separable_B core B hB hb hsep
  · obtain ⟨C,hc,hcs,_,_,hsur,hs'⟩ :=
      reflection B hB hsep hq ∅ (Set.countable_empty.isSeparable)
    let _ : IsClosed (C : Set A) := hc
    exact eq_top_of_reflection core B C hB hcs hs' (cover_of_quotientMap B C hsur)

theorem main_of_core (core : SeparableCase.{u}) : MainStatement.{u} :=
  main_of_unital (unital_of_core core)

theorem local_of_core (core : SeparableCase.{u}) : LocalStatement.{u} :=
  local_of_unital (unital_of_core core)

theorem core_of_main (hm : MainStatement.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  exact unital_of_main hm A B hB hsep (Or.inl (separable_of_ambient B))

/-- The main theorem is equivalent to the separable case with a common identity. -/
theorem main_iff_core : MainStatement.{u} ↔ SeparableCase.{u} :=
  ⟨core_of_main,main_of_core⟩

theorem local_iff_core : LocalStatement.{u} ↔ SeparableCase.{u} :=
  main_iff_local.symm.trans main_iff_core

end PureSW
end