import SWStart.CopiesFull

/-! The action of operators between two Hilbert spaces on their countable amplifications. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace ENNReal
namespace PureSW
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def replicateVec (T : H →L[ℂ] K) (x : Copies H) : Copies K :=
  ⟨fun i => T (x i),by
    have h₂ : 0 < (2 : ℝ≥0∞).toReal := by simp
    have h : ∀ i, ‖T (x i)‖ ≤ ‖(‖T‖ • x) i‖ := by
      intro i
      rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      exact T.le_opNorm _
    apply memℓp_gen
    exact Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i => Real.rpow_le_rpow (norm_nonneg _) (h i) h₂.le)
      ((lp.memℓp (‖T‖ • x)).summable h₂)⟩

def replicateOp (T : H →L[ℂ] K) : Copies H →L[ℂ] Copies K :=
  LinearMap.mkContinuous
    ({ toFun := replicateVec T
       map_add' := fun x y => lp.ext (funext fun i => map_add T (x i) (y i))
       map_smul' := fun c x => lp.ext (funext fun i => map_smul T c (x i)) } :
      Copies H →ₗ[ℂ] Copies K) ‖T‖ (by
        intro x
        have he : ‖‖T‖ • x‖ = ‖T‖ * ‖x‖ := by
          rw [norm_smul,Real.norm_of_nonneg (norm_nonneg T)]
        rw [← he]
        apply lp.norm_mono (by simp)
        intro i
        rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
        exact T.le_opNorm _)

theorem replicate_apply (T : H →L[ℂ] K) (x : Copies H) (i : ℕ) : replicateOp T x i = T (x i) := rfl

theorem replicate_slot (T : H →L[ℂ] K) (i : ℕ) (x : H) :
    replicateOp T (slot i x) = slot i (T x) := by
  apply lp.ext
  funext j
  rw [replicate_apply,slot_eq,slot_eq,lp.coeFn_single,lp.coeFn_single]
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

variable [CompleteSpace H] [CompleteSpace K]

theorem replicate_adjoint (T : H →L[ℂ] K) :
    (replicateOp T).adjoint = replicateOp T.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  apply ext_inner_left ℂ
  intro y
  rw [replicate_apply,ContinuousLinearMap.adjoint_inner_right,← slot_inner i (T y) x,
    ← slot_inner i y,← replicate_slot,ContinuousLinearMap.adjoint_inner_right]

theorem between_isometry (w : H →L[ℂ] K) (p : H →L[ℂ] H) (q : K →L[ℂ] K)
    (v : Copies H →L[ℂ] Copies H) (t : Copies K →L[ℂ] Copies K)
    (hp : ∀ z, w.adjoint (w z) = p z) (hq : ∀ z, w (w.adjoint z) = q z)
    (hw : ∀ z, w (p z) = w z)
    (hv : star v*v = 1) (ht : star t*t = 1)
    (hv' : v*star v = repeatOp p) (ht' : t*star t = repeatOp q) :
    ∃ U : Copies H ≃ₗᵢ[ℂ] Copies K, ∀ x, U x = star t (replicateOp w (v x)) := by
  let W := replicateOp w
  let L := (star t).comp (W.comp v)
  have h1 (x : Copies H) : W.adjoint (W x) = (v*star v) x := by
    rw [hv']
    unfold W
    rw [replicate_adjoint]
    exact lp.ext (funext fun i => hp (x i))
  have h2 (y : Copies K) : W (W.adjoint y) = (t*star t) y := by
    rw [ht']
    unfold W
    rw [replicate_adjoint]
    exact lp.ext (funext fun i => hq (y i))
  have h3 (x : Copies H) : W ((v*star v) x) = W x := by
    rw [hv']
    exact lp.ext (funext fun i => hw (x i))
  have h4 (x : Copies H) : L.adjoint (L x) = x := by
    unfold L
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (star t),star_star,← ContinuousLinearMap.star_eq_adjoint v]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← mul_apply_eq_comp t,← h2,h1 (v x),h3,h1,← mul_apply_eq_comp,← mul_apply_eq_comp]
    simp only [mul_assoc,hv,mul_one,one_apply_eq_self]
  have h5 (y : Copies K) : L (L.adjoint y) = y := by
    unfold L
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (star t),star_star,← ContinuousLinearMap.star_eq_adjoint v]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← mul_apply_eq_comp v,h3,h2,← mul_apply_eq_comp,← mul_apply_eq_comp]
    simp only [mul_assoc,ht,mul_one,one_apply_eq_self]
  let E : Copies H ≃ₗ[ℂ] Copies K := LinearEquiv.ofLinearMap L.toLinearMap L.adjoint.toLinearMap
    (LinearMap.ext h5) (LinearMap.ext h4)
  have hnorm (x : Copies H) : ‖L x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right,h4]
  exact ⟨⟨E,hnorm⟩,fun _ => rfl⟩

variable {A : Type*} [CStarAlgebra A]

theorem along_isometry (B : StarSubalgebra ℂ A) (σ : Rep A H) (τ : Rep A K)
    (U : H ≃ₗᵢ[ℂ] K) (hu : ∀ b ∈ B, ∀ z, U (σ b z) = τ b (U z)) :
    ∃ π : Rep A H, ExtendsOn B σ π ∧ ∀ a z, U (π a z) = τ a (U z) := by
  let π := U.symm.conjStarAlgEquiv.toStarAlgHom.comp τ
  have he (a : A) (z : H) : U (π a z) = τ a (U z) := by
    change U (U.symm (τ a (U z))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨π,?_,he⟩
  intro b hb
  apply ContinuousLinearMap.ext
  intro z
  exact U.injective ((he b z).trans (hu b hb z).symm)

end PureSW
end