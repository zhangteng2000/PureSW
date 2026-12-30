import SWStart.Matching
import SWStart.CornerLift
import SWStart.TraceAction

/-! The trace vector case of the separable branch. The conclusion no longer requires a retraction as a hypothesis. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} {H : Type v} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (τ : Rep A H)

theorem central_retract (hf : FactorImage (B.map τ)) {y : H} (hy : ‖y‖ = 1)
    (h : CentralVector B τ y) {q : H →L[ℂ] H} (hq : TraceCorner B τ y q) :
    HasRetraction B (copiesRep τ) := by
  have h0 : q ≠ 0 := by
    intro hz
    have he := hq.fix
    rw [hz,zero_apply,eq_comm] at he
    simp [he] at hy
  have hqB : ∀ a ∈ B.map τ, Commute q a := by
    rintro _ ⟨b,hb,rfl⟩
    exact hq.comm _ hb
  obtain ⟨v,hv,hv',hvb⟩ := copies_full hf hqB hq.self hq.square h0
  have hu : ‖slot 0 y‖ = 1 := ((slot 0).norm_map y).trans hy
  let _ : Nontrivial (Copies H) := ⟨slot 0 y,0,norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩
  apply retract_of_corner B (copiesRep τ) hv (fun b hb => hvb _ ⟨b,hb,rfl⟩)
  rw [hv']
  intro T ht htq a
  let S := insert q (B.map τ : Set (H →L[ℂ] H))
  have hS : ∀ t ∈ S, Commute T (repeatOp t) := by
    rintro _ (rfl|⟨b,hb,rfl⟩)
    · exact htq
    · exact ht b hb
  have hR := central_corner B τ h hq.self hq.fix hq.range
  have h' := amplify_commutation T (q*τ a*q) S hS
    (fun M hM => hR M (fun b hb => hM _ (Or.inr ⟨b,hb,rfl⟩)) (hM q (Or.inl rfl)) a)
  change Commute T (diagonalEmbed H (q*τ a*q)) at h'
  rw [map_mul,map_mul] at h'
  exact h'

theorem no_proper_via_copies [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hr : HasRetraction B (copiesRep τ)) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K)
    (U : Copies K ≃ₗᵢ[ℂ] Copies H)
    (hu : ∀ b ∈ B, ∀ z, U (copiesRep σ b z) = copiesRep τ b (U z)) :
    ¬ ProperRestriction B σ := by
  let _ : SeparableSpace (Copies H) := copies_separable
  have hi (b : A) (hb : b ∈ B) (t : Copies H) :
      U.symm (copiesRep τ b t) = copiesRep σ b (U.symm t) := by
    apply U.injective
    rw [U.apply_symm_apply,hu b hb,U.apply_symm_apply]
  obtain ⟨π,hπ,hU⟩ := along_isometry B (copiesRep τ) (copiesRep σ) U.symm hi
  obtain ⟨F,hF,hfix,hval⟩ := hr
  have hf (b) (hb : b ∈ B) : F b = π b := (hfix b hb).trans (hπ b hb).symm
  have hd (a) : DoubleCommutes (B.map π) (F a) := by
    intro T ht
    apply hval a
    rintro _ ⟨b,hb,rfl⟩
    change Commute T (copiesRep τ b)
    rw [← hπ b hb]
    exact ht _ ⟨b,hb,rfl⟩
  intro hp
  apply retract_rigidity B π hsep F hF hf hd
  apply proper_along B (copiesRep σ) π U _ (proper_copies B σ hp)
  intro a z
  apply U.symm.injective
  rw [U.symm_apply_apply,hU,U.symm_apply_apply]

def HasTraceVector (B : StarSubalgebra ℂ A) (σ : Rep A H) : Prop :=
  ∃ x : H, ‖x‖ = 1 ∧
    ∀ a b : B, vectorFunctional σ x ((a:A)*b) = vectorFunctional σ x ((b:A)*a)

theorem small_trace_rigidity [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map τ)) (hs : SmallFiber B τ) (htr : HasTraceVector B τ) :
    ¬ ProperRestriction B τ := by
  obtain ⟨x,hx,htr'⟩ := htr
  obtain ⟨f,hsf,he,hc⟩ := trace_lift_small B τ hsep hf hx hs htr'
  obtain ⟨K,_,_,_,_,σ,y,hy,hf',hσ,⟨U,hu⟩,q,hq⟩ :=
    matching_representation B τ hsep hf hx hsf he
  have hcv : CentralVector B σ y := by
    unfold CentralVector
    rw [hf']
    exact hc
  exact no_proper_via_copies B σ hsep (central_retract B σ hσ hy hcv hq) τ U hu

end PureSW
end