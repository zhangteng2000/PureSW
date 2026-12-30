import SWStart.States
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Linarith

/-! Lemma 2.2. Pointwise weak operator convergence implies pointwise strong-star convergence along any filter. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {A H ι : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}

omit [CompleteSpace H] in
theorem strong_of_two_moments (v : ι → H) (w : H)
    (h₁ : Tendsto (fun i => ⟪w,v i⟫_ℂ) l (𝓝 ⟪w,w⟫_ℂ))
    (h₂ : Tendsto (fun i => ⟪v i,v i⟫_ℂ) l (𝓝 ⟪w,w⟫_ℂ)) :
    Tendsto v l (𝓝 w) := by
  have h1 := (Complex.continuous_re.tendsto _).comp h₁
  have h2 := (Complex.continuous_re.tendsto _).comp h₂
  have h3 := ((tendsto_const_nhds (x := ‖w‖ ^ 2)).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul h1)).add h2
  have hnorm (z : H) : (⟪z,z⟫_ℂ).re = ‖z‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) z
  have h0 : ‖w‖^2 - 2 * (⟪w,w⟫_ℂ).re + (⟪w,w⟫_ℂ).re = 0 := by
    rw [hnorm]; ring
  rw [h0] at h3
  have ht : Tendsto (fun i => ‖w - v i‖ ^ 2) l (𝓝 0) := by
    apply h3.congr'
    filter_upwards with i
    change ‖w‖^2 - 2 * (⟪w,v i⟫_ℂ).re + (⟪v i,v i⟫_ℂ).re = ‖w-v i‖^2
    rw [hnorm]
    exact (norm_sub_sq (𝕜 := ℂ) w (v i)).symm
  have ht' := (Real.continuous_sqrt.tendsto _).comp ht
  rw [Real.sqrt_zero] at ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply ht'.congr'
  filter_upwards with i
  exact (Real.sqrt_sq (norm_nonneg _)).trans (norm_sub_rev _ _)

theorem vector_square (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) (ξ : H) :
    ⟪ξ, π (star a * a) ξ⟫_ℂ = ⟪π a ξ,π a ξ⟫_ℂ := by
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem pointwise_strongStar_of_weak
    (σ : ι → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ a : A, ∀ ξ η : H, Tendsto (fun i => ⟪η, σ i a ξ⟫_ℂ) l (𝓝 ⟪η,π a ξ⟫_ℂ))
    (a : A) (ξ : H) :
    Tendsto (fun i => σ i a ξ) l (𝓝 (π a ξ)) ∧
      Tendsto (fun i => star (σ i a) ξ) l (𝓝 (star (π a) ξ)) := by
  have ht (b : A) : Tendsto (fun i => σ i b ξ) l (𝓝 (π b ξ)) := by
    apply strong_of_two_moments _ _ (h b ξ (π b ξ))
    simpa only [vector_square] using h (star b * b) ξ ξ
  exact ⟨ht a,by simpa only [map_star] using ht (star a)⟩

end PureSW
end