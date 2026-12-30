import SWStart.TraceBranch

/-! A trace vector for the countably amplified restriction rules out the separable case. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} {H : Type v} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem vector_transport {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (τ : Rep A K) (U : H ≃ₗᵢ[ℂ] K)
    (hu : ∀ b ∈ B, ∀ z, U (σ b z) = τ b (U z)) : vectorSet B τ ⊆ vectorSet B σ := by
  rintro _ ⟨π,he,x,rfl⟩
  obtain ⟨ρ,hρ,hU⟩ := along_isometry B σ π U (by
    intro b hb z
    rw [he b hb,hu b hb])
  refine ⟨ρ,hρ,U.symm x,ContinuousLinearMap.ext fun a => ?_⟩
  change ⟪x,π a x⟫_ℂ = ⟪U.symm x,ρ a (U.symm x)⟫_ℂ
  rw [← U.inner_map_map (U.symm x),hU,U.apply_symm_apply]

theorem small_copies [IsClosed (B : Set A)] [SeparableSpace H] (hf : FactorImage (B.map σ))
    {x : H} (hx : ‖x‖ = 1) (hs : SmallFiber B σ) : SmallFiber B (copiesRep σ) := by
  let _ : SeparableSpace (Copies H) := copies_separable
  let s : Rep B H := σ.comp B.subtype
  let t : Rep B (Copies H) := (copiesRep σ).comp B.subtype
  have he : vectorFunctional s x = vectorFunctional t (slot 0 x) := by
    apply ContinuousLinearMap.ext
    intro b
    change ⟪x,σ b x⟫_ℂ = ⟪slot 0 x,copiesRep σ b (slot 0 x)⟫_ℂ
    rw [copies_slot,LinearIsometry.inner_map_map]
  obtain ⟨w,hw⟩ := match_vector s t x (slot 0 x) he
  have hy : ‖slot 0 x‖ = 1 := ((slot 0).norm_map x).trans hx
  obtain ⟨⟨U,hu⟩,_⟩ := amplify_matched B σ (copiesRep σ) hx hy hf (copies_factor B hf)
    (show Matched B σ (copiesRep σ) x (slot 0 x) w from hw)
  unfold SmallFiber at hs ⊢
  exact hs.mono (vector_transport B _ _ U hu)

theorem small_no_trace (hin : FactorInputs B σ) (hs : SmallFiber B σ) :
    ¬ HasTraceVector B (copiesRep σ) := by
  obtain ⟨hB,hA,hsep,hH,⟨x,hx⟩,hp,hf,_⟩ := hin
  let _ : IsClosed (B : Set A) := hB
  let _ : SeparableSpace A := hA
  let _ : SeparableSpace H := hH
  let _ : SeparableSpace (Copies H) := copies_separable
  intro h
  exact small_trace_rigidity B _ hsep (copies_factor B hf) (small_copies B σ hf hx hs) h
    (proper_copies B σ hp)

/-- In the separable case it remains to consider representations whose restrictions have no trace vector even after countable amplification. -/
def NoTraceStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → SmallFiber B σ → NormPoint B (copiesRep σ) →
    AllFactors B σ → AllLinked B σ → (¬ HasTraceVector B (copiesRep σ)) → HasRetraction B σ

theorem retraction_of_no_trace (h : NoTraceStep.{u}) : RetractionStep.{u} := by
  intro A _ B K _ _ _ σ hin hs hz hf hl
  exact h A B K σ hin hs hz hf hl (small_no_trace B σ hin hs)

theorem core_after_trace (hr : NoTraceStep.{u}) (hf : LargeFlatStep.{u}) :
    SeparableCase.{u} := core_of_two_steps (retraction_of_no_trace hr) hf

theorem main_after_trace (hr : NoTraceStep.{u}) (hf : LargeFlatStep.{u}) :
    MainStatement.{u} := main_of_core (core_after_trace hr hf)

theorem local_after_trace (hr : NoTraceStep.{u}) (hf : LargeFlatStep.{u}) :
    LocalStatement.{u} := local_of_core (core_after_trace hr hf)

end PureSW
end