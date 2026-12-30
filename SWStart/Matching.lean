import SWStart.AmplifyMatch
import SWStart.TraceCentral
import SWStart.TwoSteps

/-! Realize every extension of a vector state on B as a vector state on an amplified representation with fixed restriction. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} {H : Type v} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    [SeparableSpace A] (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (σ : Rep A H) {x : H}

theorem matching_representation (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map σ)) (hx : ‖x‖ = 1) {f : A →L[ℂ] ℂ} (h : f ∈ states A)
    (he : ∀ b : B, f (b:A) = vectorFunctional σ x b) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (τ : Rep A K) (y : K),
      ‖y‖ = 1 ∧ vectorFunctional τ y = f ∧ FactorImage (B.map τ) ∧
      (∃ U : Copies H ≃ₗᵢ[ℂ] Copies K,
        ∀ b ∈ B, ∀ z, U (copiesRep σ b z) = copiesRep τ b (U z)) ∧
      ∃ q, TraceCorner B τ y q := by
  obtain ⟨K,_,_,_,τ,y,hf',hd⟩ := cyclic_representation h
  subst f
  have hcont : Continuous (cyclicMap τ y) := by
    let T := (cyclicMap τ y).mkContinuous ‖y‖ (by
      intro a
      rw [mul_comm]
      exact ((τ a).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le τ a) (norm_nonneg _)))
    exact T.continuous
  let _ : SeparableSpace K := hd.separableSpace hcont
  have hy : ‖y‖ = 1 := by
    have h' := (vectorFunctional_norm τ y).symm.trans h.1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  let s : Rep B H := σ.comp B.subtype
  let t : Rep B K := τ.comp B.subtype
  have he' : vectorFunctional s x = vectorFunctional t y :=
    ContinuousLinearMap.ext (fun b => (he b).symm)
  obtain ⟨w,hw⟩ := match_vector s t x y he'
  have hw' : Matched B σ τ x y w := hw
  have hτ := match_factor hsep hf hw' hy hd
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,τ,y,hy,rfl,hτ,
    amplify_matched B σ τ hx hy hf hτ hw'⟩

theorem all_vector_extensions (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map σ)) (hx : ‖x‖ = 1) {f : A →L[ℂ] ℂ} (h : f ∈ states A)
    (he : ∀ b : B, f (b:A) = vectorFunctional σ x b) :
    f ∈ vectorSet B (copiesRep σ) := by
  obtain ⟨K,_,_,_,_,τ,y,_,rfl,_,⟨U,hu⟩,_⟩ := matching_representation B σ hsep hf hx h he
  obtain ⟨π,hπ,hU⟩ := along_isometry B _ _ U hu
  let z := U.symm (slot 0 y)
  have hz : U z = slot 0 y := U.apply_symm_apply _
  refine ⟨π,hπ,z,ContinuousLinearMap.ext fun a => ?_⟩
  change ⟪y,τ a y⟫_ℂ = ⟪z,π a z⟫_ℂ
  rw [← U.inner_map_map z,hU,hz,copies_slot,LinearIsometry.inner_map_map]

theorem trace_lift_small (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map σ)) (hx : ‖x‖ = 1)
    (hs : SmallFiber B σ)
    (htr : ∀ a b : B, vectorFunctional σ x ((a:A)*b) = vectorFunctional σ x ((b:A)*a)) :
    ∃ f ∈ states A, (∀ b : B, f (b:A) = vectorFunctional σ x b) ∧
      ∀ a : A, ∀ b : B, f ((b:A)*a) = f (a*(b:A)) := by
  let φ := restrictState B (vectorFunctional σ x)
  have hφ := restrict_mem_states B (unit_state σ hx)
  have hsub : WeakDual.toStrongDual '' weakFibre B φ ⊆ vectorSet B (copiesRep σ) := by
    rintro _ ⟨f,hf',rfl⟩
    exact all_vector_extensions B σ hsep hf hx (weakFibre_state B hφ hf') hf'.2
  exact trace_central_extension B hφ htr (show IsSeparable _ from (show IsSeparable (vectorSet B (copiesRep σ)) from hs).mono hsub)

end PureSW
end