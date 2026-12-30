import SWStart.CenterFlat
import SWStart.Nonseparable

/-! A dichotomy for a common restriction. Nonseparability of the vector functionals leads directly to the disjoint assembly of Section 4.
    A flat extension forces norm separability of the vector functionals and the existence of a common point of norm continuity. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]

theorem norm_or_disjoint [SeparableSpace A] [SeparableSpace K] (B : StarSubalgebra ℂ A)
    {σ : Rep A K} (hc : FactorImage (B.map σ)) :
    (IsSeparable (vectorSet B σ) ∧ NormPoint B σ) ∨ DisjointSupply B (copiesRep σ) := by
  by_cases h : IsSeparable (vectorSet B σ)
  · exact Or.inl ⟨h,point_of_separable B σ h⟩
  · exact Or.inr (disjoint_of_nonseparable B hc h)

theorem norm_branch_of_flat (B : StarSubalgebra ℂ A) {σ : Rep A K}
    (hin : FactorInputs B σ) {ρ : Rep A (Copies K)}
    (he : ExtendsOn B (copiesRep σ) ρ) (hf : AbelianFlat (copiesRep ρ)) :
    IsSeparable (vectorSet B (copiesRep σ)) ∧ NormPoint B (copiesRep σ) ∧
    ¬ CentralSupply B (copiesRep σ) := by
  obtain ⟨hB,hA,hsep,hK,⟨x,hx⟩,_,hc,_,_⟩ := hin
  let _ : IsClosed (B : Set A) := hB
  let _ : SeparableSpace A := hA
  let _ : SeparableSpace K := hK
  let _ : SeparableSpace (Copies K) := copies_separable
  let _ : SeparableSpace (Copies (Copies K)) := copies_separable
  rcases norm_or_disjoint B (copies_factor B hc) with h | h
  · exact ⟨h.1,h.2,fun hz => central_flat_obstruction B hsep hc hx hz he hf⟩
  · exfalso
    have hs : DisjointSupply B (copiesRep ρ) := by
      intro m
      obtain ⟨π,hp,hd⟩ := h m
      refine ⟨π,?_,hd⟩
      intro i b hb
      rw [hp i b hb]
      exact congrArg repeatOp (he b hb).symm
    have hy : ‖slot 0 (slot 0 x)‖ = 1 := by rw [LinearIsometry.norm_map,LinearIsometry.norm_map,hx]
    exact contradiction_of_shift B _ hsep (copies_shift_model ρ) hs hf hy

/-- The rigidity hypothesis of Section 3 rules out proper inclusion when the smaller factor is diffuse, the number of central blocks is bounded,
    and the vector functionals form a norm-separable set and have a common point of continuity. -/
def RigidityStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → IsSeparable (vectorSet B (copiesRep σ)) →
    NormPoint B (copiesRep σ) → (¬ CentralSupply B (copiesRep σ)) → False

theorem core_of_rigidity_flat (hr : RigidityStep.{u}) (hf : FlatStep.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  by_contra hn
  obtain ⟨K,_,_,_,_,σ,x,hx,hp,hc,hd,ht⟩ := proper_diffuse_factor B hsep hn
  have hin : FactorInputs B σ := ⟨hB,hA,hsep,inferInstance,⟨x,hx⟩,hp,hc,hd,ht⟩
  obtain ⟨ρ,he,hflat⟩ := hf A B K σ hin
  obtain ⟨hs,hpt,hz⟩ := norm_branch_of_flat B hin he hflat
  exact hr A B K σ hin hs hpt hz

theorem main_of_rigidity_flat (hr : RigidityStep.{u}) (hf : FlatStep.{u}) : MainStatement.{u} :=
  main_of_core (core_of_rigidity_flat hr hf)

theorem local_of_rigidity_flat (hr : RigidityStep.{u}) (hf : FlatStep.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_rigidity_flat hr hf)

end PureSW
end