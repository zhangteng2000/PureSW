import SWStart.ExtensionSpace

/-! Diagonal uniqueness in the compactification gives neighborhood control as in Section 2. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

/-- Here we require uniqueness only in the pointwise weak operator closure of the extension space. -/
def UniqueOnDiagonal (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H)) : Prop :=
  ∀ p : Envelope B ρ, (∀ n, ∀ d ∈ D n, ∀ a, Commute d (observe B ρ p a)) →
    ∀ a, observe B ρ p a = π a

def diagonalSlice (S : Set (H →L[ℂ] H)) : Set (Envelope B ρ) :=
  {p | ∀ d ∈ S, ∀ a, Commute d (observe B ρ p a)}

theorem diagonalSlice_closed (S : Set (H →L[ℂ] H)) : IsClosed (diagonalSlice B ρ S) := by
  have he : diagonalSlice B ρ S = {p : Envelope B ρ | ∀ d : S, ∀ a : A, ∀ x y : H,
      ⟪d.val.adjoint y, observe B ρ p a x⟫_ℂ = ⟪y,observe B ρ p a (d.val x)⟫_ℂ} := by
    ext p
    constructor
    · intro hp d a x y
      have h : d.val (observe B ρ p a x) = observe B ρ p a (d.val x) :=
        DFunLike.congr_fun (hp d.val d.property a).eq x
      rw [ContinuousLinearMap.adjoint_inner_left,h]
    · intro hp d hd a
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℂ
      intro y
      have h := hp ⟨d,hd⟩ a x y
      rw [ContinuousLinearMap.adjoint_inner_left] at h
      exact h
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun a =>
    isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (observe_cont B ρ a x (d.val.adjoint y)) (observe_cont B ρ a _ y)

/-- The neighborhood conclusion of Lemma 2.2 uses only monotonicity, diagonal uniqueness in the compactification, and the prescribed open neighborhood. -/
theorem lock_extension {z : Xset B ρ} {D : ℕ → Set (H →L[ℂ] H)}
    (hm : Monotone D) (hu : UniqueOnDiagonal B ρ (extRep B ρ z) D)
    (V : Set (Xset B ρ)) (hv : IsOpen V) (hz : z ∈ V) :
    ∃ N, ∀ n ≥ N, ∀ w : Xset B ρ, (∀ d ∈ D n, ∀ a, Commute d (extRep B ρ w a)) → w ∈ V := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  let K (n : ℕ) := diagonalSlice B ρ (D n)
  have hcl (n) : IsClosed (K n) := diagonalSlice_closed B ρ _
  have hdec : Antitone K := fun _ _ h _ hp d hd => hp d (hm h hd)
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  have hi : (⋂ n, K n) ⊆ U := by
    intro p hp
    have h := hu p (mem_iInter.mp hp)
    have he : p = z.val := by
      apply Subtype.ext
      apply fieldOp_injective
      funext a
      exact (h a).trans (extRep_eq B ρ z a)
    rw [he]
    exact hz
  obtain ⟨N,hN⟩ := nested_inside K hdec (hcl 0).isCompact hcl ho hi
  refine ⟨N,fun n hn w hw => hN (hdec hn (show w.val ∈ K n from ?_))⟩
  intro d hd a
  rw [← extRep_eq]
  exact hw d hd a

/-- A Sakai-type uniqueness result for linear contractions implies uniqueness in the compactification. -/
theorem diagonal_of_contraction (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H))
    (hu : ∀ T : A →L[ℂ] (H →L[ℂ] H), ‖T‖ ≤ 1 → (∀ b ∈ B, T b = ρ b) →
      (∀ n, ∀ d ∈ D n, ∀ a, Commute d (T a)) → ∀ a, T a = π a) :
    UniqueOnDiagonal B ρ π D := by
  intro p hp
  apply hu (observeLinear B ρ p) _ (observe_restrict B ρ p) hp
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  exact observe_norm B ρ p a

end PureSW
end