import SWStart.Category
import SWStart.MatrixTests

/-! Step 2 of Proposition 4.2. BlockConditions specifies the blocks, limiting estimates
    and neighborhood conditions. This file proves that these conditions imply density. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H X : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace X]

def centralizerBall (S : Set (H →L[ℂ] H)) : Set (weakBall H) :=
  {k | ∀ a ∈ S, Commute (ballOp k) a}

theorem centralizerBall_closed (S : Set (H →L[ℂ] H)) : IsClosed (centralizerBall S) := by
  have he : centralizerBall S = {k : weakBall H | ∀ (a : S) (x y : H),
      ⟪ballOp k (a.val x),y⟫_ℂ = ⟪ballOp k x,a.val.adjoint y⟫_ℂ} := by
    ext k
    constructor
    · intro h a x y
      have ht : ballOp k (a.val x) = a.val (ballOp k x) :=
        DFunLike.congr_fun (h _ a.property).eq x
      rw [ht,ContinuousLinearMap.adjoint_inner_right]
    · intro h a ha
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      have ht := h ⟨a,ha⟩ x y
      rw [ContinuousLinearMap.adjoint_inner_right] at ht
      exact ht
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (ballOp_continuous _ _) (ballOp_continuous _ _)

def CentralBlock (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : Set (H →L[ℂ] H)) : Prop :=
  (∀ d ∈ D, ∀ a : A, Commute d (π a)) ∧
  ∀ T : H →L[ℂ] H, (∀ a, Commute T (π a)) → ∀ d ∈ D, Commute T d

/-- Three block conditions in lines 2277–2396 of the manuscript.
    They give a small bound on the limiting commutant, the neighborhood from Lemma 2.2
    and the central blocks from Lemma 4.1. -/
def BlockConditions (B : StarSubalgebra ℂ A) (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) : Prop :=
  ∀ x y : H, ∀ ε : ℝ, 0 < ε → ∀ V : Set X, IsOpen V → V.Nonempty →
    ∃ z ∈ V, ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧
      (∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ b ∈ B, Commute T (σ z b)) →
        (∀ n, ∀ d ∈ D n, Commute T d) → ‖matrixTest e x y T‖ < ε) ∧
      (∃ N, ∀ n ≥ N, ∀ w : X, (∀ d ∈ D n, ∀ a : A, Commute d (σ w a)) → w ∈ V) ∧
      (∀ n, ∃ w : X, CentralBlock (σ w) (D n))

theorem denseTests_of_blocks (B : StarSubalgebra ℂ A)
    (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H)
    (hfix : ∀ z w : X, ∀ b ∈ B, σ z b = σ w b)
    (hb : BlockConditions B σ e) : DenseTests σ e := by
  intro x y ε hε p
  apply mem_closure_iff.mpr
  intro V hv hp
  obtain ⟨z,_,D,hm,hs,⟨N,hN⟩,hblk⟩ := hb x y ε hε V hv ⟨p,hp⟩
  let K (n : ℕ) := centralizerBall ((σ z '' (B : Set A)) ∪ D n)
  have hk (n : ℕ) : IsClosed (K n) := centralizerBall_closed _
  have hdec : Antitone K := by
    intro m n hmn k hkn a ha
    exact hkn a ((union_subset_union (Subset.refl _) (hm hmn)) ha)
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  have hsmall (k : weakBall H) (h : k ∈ ⋂ n, K n) : ‖matrixTest e x y (ballOp k)‖ < ε :=
    hs _ (ballOp_le k)
      (fun b hB => (mem_iInter.mp h 0) _ (Or.inl ⟨b,hB,rfl⟩))
      (fun n d hd => (mem_iInter.mp h n) _ (Or.inr hd))
  obtain ⟨M,hM⟩ := eventually_small_on_nested K hdec (hk 0).isCompact hk
    _ (matrixTest_continuous e x y) ε hsmall
  obtain ⟨w,hw,hw'⟩ := hblk (max N M)
  refine ⟨w,hN _ (le_max_left _ _) w hw,?_⟩
  intro T hT hcom
  obtain ⟨k,rfl⟩ := ballOp_surj T hT
  apply hM (max N M) (le_max_right _ _) k
  rintro a (⟨b,hb',rfl⟩|ha)
  · rw [hfix z w b hb']
    exact hcom b
  · exact hw' _ hcom a ha

end PureSW
end
