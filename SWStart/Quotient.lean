import SWStart.Hull

/-! Section 5. Quotient isometries, surjectivity and separable subalgebras. -/
noncomputable section
open Set Metric TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

abbrev subspace {E : Type*} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E] [StarModule ℂ E] (B : StarSubalgebra ℂ E) := B.toSubalgebra.toSubmodule
abbrev Q {E : Type*} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E] [StarModule ℂ E] (B : StarSubalgebra ℂ E) := E ⧸ subspace B

/-- The linear map induced by the inclusion of C in A. -/
def quotientMap (B C : StarSubalgebra ℂ A) :
    Q (inside B C) →ₗ[ℂ] Q B :=
  (subspace (inside B C)).mapQ (subspace B) (subspace C).subtype
    (by intro x hx; exact hx)

@[simp] theorem quotientMap_mk (B C : StarSubalgebra ℂ A) (x : C) :
    quotientMap B C ((subspace (inside B C)).mkQ x) = (subspace B).mkQ (x : A) := rfl

def PreservesDistance (B C : StarSubalgebra ℂ A) : Prop :=
  ∀ x ∈ (C : Set A), infDist x ((B : Set A) ∩ (C : Set A)) = infDist x (B : Set A)

theorem norm_quotientMap (B C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]
    (h : PreservesDistance B C) (z : Q (inside B C)) :
    ‖quotientMap B C z‖ = ‖z‖ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (subspace (inside B C)) z
  change ‖(subspace B).mkQ (x : A)‖ = ‖(subspace (inside B C)).mkQ x‖
  rw [quotient_norm_eq_infDist, quotient_norm_eq_infDist]
  have him : (fun y : C => (y : A)) '' (subspace (inside B C) : Set C) =
      (B : Set A) ∩ (C : Set A) := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · exact fun ha => ⟨⟨a, ha.2⟩, ha.1, rfl⟩
  have hi : Isometry (fun y : C => (y : A)) := isometry_subtype_coe
  rw [← infDist_image hi, him]
  exact (h x x.property).symm

def quotientIsometry (B C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]
    (h : PreservesDistance B C) : Q (inside B C) →ₗᵢ[ℂ] Q B where
  toLinearMap := quotientMap B C
  norm_map' := norm_quotientMap B C h

/-- The induced map is a surjective isometry and C contains the prescribed separable set. -/
theorem quotient_hull (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hq : SeparableSpace (Q B)) (s : Set A) (hs : IsSeparable s) :
    ∃ C : StarSubalgebra ℂ A, IsClosed (C : Set A) ∧ SeparableSpace C ∧
      s ⊆ (C : Set A) ∧ PreservesDistance B C ∧ Function.Surjective (quotientMap B C) := by
  let _ : SeparableSpace (Q B) := hq
  obtain ⟨d, hdc, hd⟩ := exists_countable_dense (Q B)
  choose r hr using Submodule.Quotient.mk_surjective (subspace B)
  obtain ⟨C, hc, hCs, hsub, hdist⟩ := separable_hull B (s ∪ r '' d)
    (hs.union (hdc.image _).isSeparable)
  let _ : IsClosed (C : Set A) := hc
  let _ : IsClosed (subspace B : Set A) := hB
  let _ : IsClosed (subspace (inside B C) : Set C) := inside_closed B C hB
  let F := quotientIsometry B C hdist
  have closed : IsClosed (Set.range (quotientMap B C)) := F.isometry.isClosedEmbedding.isClosed_range
  have hin : d ⊆ Set.range (quotientMap B C) := by
    intro z hz
    let x : C := ⟨r z, hsub (Or.inr ⟨z, hz, rfl⟩)⟩
    exact ⟨(subspace (inside B C)).mkQ x, hr z⟩
  exact ⟨C, hc, hCs, subset_union_left.trans hsub, hdist,
    fun z => closure_minimal hin closed (hd z)⟩

theorem cover_of_quotientMap (B C : StarSubalgebra ℂ A)
    (h : Function.Surjective (quotientMap B C)) :
    ∀ a : A, ∃ c : C, a - (c : A) ∈ B := by
  apply cover_of_surjective
  intro z
  obtain ⟨q, hq⟩ := h z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (subspace (inside B C)) q
  exact ⟨x, hq⟩

end PureSW
end