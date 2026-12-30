import SWStart.Copies

/-! Countable amplification preserves disjointness. Extract the matrix entries of an intertwiner one coordinate at a time. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π ρ : Rep A H}

theorem slot_adjoint (i : ℕ) (x : Copies H) :
    (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint x = x i := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact slot_inner _ _ _

theorem copies_disjoint (h : NoIntertwiner π ρ) :
    NoIntertwiner (copiesRep π) (copiesRep ρ) := by
  intro T ht
  apply copies_ext
  intro j x
  apply lp.ext
  funext i
  let S := (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
    (T.comp (slot j).toContinuousLinearMap)
  have hs (v : H) : S v = T (slot j v) i := slot_adjoint i _
  have he : S = 0 := by
    apply h
    intro a
    apply ContinuousLinearMap.ext
    intro v
    change S (ρ a v) = π a (S v)
    rw [hs,hs,← copies_slot]
    have heq : T (copiesRep ρ a (slot j v)) = copiesRep π a (T (slot j v)) :=
      DFunLike.congr_fun (ht a) (slot j v)
    rw [heq]
    rfl
  exact (hs x).symm.trans (DFunLike.congr_fun he x)

theorem copies_supply (B : StarSubalgebra ℂ A) (h : DisjointSupply B ρ)
    (he : ExtendsOn B ρ π) : DisjointSupply B (copiesRep π) := by
  intro m
  obtain ⟨τ,ht,hd⟩ := h m
  refine ⟨fun i => copiesRep (τ i),?_,fun i j hij => copies_disjoint (hd i j hij)⟩
  intro i b hb
  change repeatOp (τ i b) = repeatOp (π b)
  rw [ht i b hb,he b hb]

end PureSW
end