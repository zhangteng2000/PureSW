import SWStart.DiagonalUniqueness

/-! A common starting point for Proposition 4.2 and Theorem 1.2.
    FactorData collects the remaining hypotheses on factors, giving a parametrized implication. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

def HasLevels (D : ℕ → Set (H →L[ℂ] H)) : Prop :=
  ∃ (m : ℕ → ℕ) (P : ∀ n, Fin (m n) → H →L[ℂ] H), Levels D P

/-- We require a product-type maximal abelian subalgebra only for countably amplified representations. -/
def ProductDiagonals : Prop :=
  ∀ π : Rep A H, ExtendsOn B τ π → Amplified B τ π →
    ∃ D, RegularChain B τ π D ∧ HasLevels D

/-- Use only matrix coefficients and unitaries in the commutant of a fixed representation. -/
def BaseFlatness : Prop :=
  ∀ D, RegularChain B τ τ D → HasLevels D → FlatDiagonal τ D

structure ShiftModel : Prop where
  pair : ∃ u w : H →L[ℂ] H, SplitPair u w ∧ TailVanishes w ∧
    (∀ a, Commute u (τ a)) ∧ (∀ a, Commute w (τ a))

theorem model_shifts (hm : ShiftModel τ) :
    InfiniteMultiplicity τ ∧ MovingFrames B τ ∧ Amplified B τ τ := by
  obtain ⟨u,w,h,ht,hu,hw⟩ := hm.pair
  have he := shift_frame B τ h ht (fun b _ => hu b) (fun b _ => hw b)
  exact ⟨split_infinite τ h hu hw,shift_moving B τ h ht (fun b _ => hu b) (fun b _ => hw b),
    τ,_,fun _ _ => rfl,he,fun i a => (((hw a).pow_left i).mul_left (hu a)).eq.symm⟩

theorem locked_amplifications [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hp : ProductDiagonals B τ) (π : Rep A H) (he : ExtendsOn B τ π)
    (ha : Amplified B τ π) : Lockable B τ π := by
  obtain ⟨D,hD,_,_,hl⟩ := hp π he ha
  exact ⟨D,hD.inc,hD.full,diagonal_uniqueness B τ hsep he hD.inc hD.comm hD.maximal hl⟩

theorem model_diagonals [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hm : ShiftModel τ) (hp : ProductDiagonals B τ) (hf : BaseFlatness B τ)
    {e : H} (he : ‖e‖ = 1) :
    ¬ ScalarCommutant τ (B : Set A) ∧ DenseDiagonals B τ e := by
  obtain ⟨hi,hframes,ha⟩ := model_shifts B τ hm
  have ht : ExtendsOn B τ τ := fun _ _ => rfl
  obtain ⟨D,hD,hl⟩ := hp τ ht ha
  have hflat := hf D hD hl
  obtain ⟨_,_,hl⟩ := hl
  exact ⟨nonscalar_of_multiplicity B τ τ ht hi he,
    dense_from_flat B τ ht hframes hi (locked_amplifications B τ hsep hp) hD
      (diagonal_uniqueness B τ hsep ht hD.inc hD.comm hD.maximal hl) hflat he⟩

/-- The representation-theoretic data for this reduction all concern the same restriction to B. -/
def FactorData : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A → SeparatesOn (B : Set A) (pureStates A) → B ≠ ⊤ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (τ : Rep A H) (e : H),
      ‖e‖ = 1 ∧ ShiftModel τ ∧ DisjointSupply B τ ∧ ProductDiagonals B τ ∧ BaseFlatness B τ

theorem construction_of_factor_data (h : FactorData.{u}) : DiagonalConstruction.{u} := by
  intro A _ B hB hA hsep hn
  let _ : IsClosed (B : Set A) := hB
  let _ : SeparableSpace A := hA
  obtain ⟨K,_,_,_,_,π,e,he,hm,hs,hp,hf⟩ := h A B hB hA hsep hn
  obtain ⟨hr,hd⟩ := model_diagonals B π hsep hm hp hf he
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,π,e,he,hr,hs,hd⟩

theorem core_of_factor_data (h : FactorData.{u}) : SeparableCase.{u} :=
  core_of_diagonals (construction_of_factor_data h)

theorem main_of_factor_data (h : FactorData.{u}) : MainStatement.{u} :=
  main_of_core (core_of_factor_data h)

theorem local_of_factor_data (h : FactorData.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_factor_data h)

end PureSW
end