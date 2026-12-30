import SWStart.FactorReduction

/-! If the smaller bicommutant has a scalar corner, all extensions agree on that corner. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

structure AtomicCorner (C : StarSubalgebra ℂ (H →L[ℂ] H)) (p : H →L[ℂ] H) : Prop where
  self : star p = p
  square : p*p = p
  nonzero : p ≠ 0
  belong : DoubleCommutes C p
  scalar : ∀ T ∈ C, ∃ z : ℂ, p*T*p = z • p

theorem unit_state (σ : Rep A H) {x : H} (hx : ‖x‖ = 1) : vectorFunctional σ x ∈ states A := by
  have h := vector_state σ (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  rwa [hx,one_pow,inv_one,one_smul] at h

variable (B : StarSubalgebra ℂ A) (σ : Rep A H) [IsClosed (B : Set A)]
    [SeparableSpace A] {p : H →L[ℂ] H}

theorem atomic_pure (hp : AtomicCorner (B.map σ) p) {x : H} (hx : ‖x‖ = 1) (hpx : p x = x) :
    vectorFunctional (σ.comp B.subtype) x ∈ pureStates B := by
  let τ : Rep B H := σ.comp B.subtype
  apply pure_from_probes (unit_state τ hx)
  intro i k
  let b := denseSeq B i
  obtain ⟨z,hz⟩ := hp.scalar (τ b) ⟨b,b.property,rfl⟩
  let y := τ (b-z • (1:B)) x
  have hy : p y = 0 := by
    have he : p (τ b (p x)) = z • p x := DFunLike.congr_fun hz x
    rw [hpx] at he
    unfold y
    rw [map_sub,map_smul,map_one,sub_apply,smul_apply,one_apply_eq_self,
      map_sub,map_smul,he,hpx,sub_self]
  have hδ : 0 < 1 / ((k:ℝ)+1) := one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  obtain ⟨_,⟨c,hc,rfl⟩,hh⟩ := mixed_approx hp.belong x y hδ
  rw [hp.self,hpx,hy,sub_zero,norm_sub_rev] at hh
  refine ⟨⟨c,hc⟩,z,?_⟩
  rw [probe_energy,map_sub,map_one,map_star,sub_apply,one_apply_eq_self,map_mul,mul_apply_eq_comp]
  exact hh.le

theorem atomic_compression (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hp : AtomicCorner (B.map σ) p)
    {ρ : Rep A H} (he : ExtendsOn B σ ρ) (a : A) : p*σ a*p = p*ρ a*p := by
  have hu (x : H) (hx : ‖x‖ = 1) (hx' : p x = x) :
      vectorFunctional σ x = vectorFunctional ρ x := by
    apply unique_extension B hsep (atomic_pure B σ hp hx hx') (unit_state σ hx) (unit_state ρ hx)
    · intro b
      rfl
    · intro b
      change ⟪x,ρ b x⟫_ℂ = ⟪x,σ b x⟫_ℂ
      rw [he b b.property]
  have hdiag (x : H) (hx' : p x = x) : ⟪x,σ a x⟫_ℂ = ⟪x,ρ a x⟫_ℂ := by
    by_cases h0 : x = 0
    · simp [h0]
    let y := (‖x‖ : ℂ)⁻¹ • x
    have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) h0
    have hp' : p y = y := by unfold y; rw [map_smul,hx']
    have heq : ⟪y,σ a y⟫_ℂ = ⟪y,ρ a y⟫_ℂ := DFunLike.congr_fun (hu y hy hp') a
    have hs : x = (‖x‖ : ℂ) • y :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)) x).symm
    have hscale (z : ℂ) (v : H) (h : ⟪v,σ a v⟫_ℂ = ⟪v,ρ a v⟫_ℂ) :
        ⟪z • v,σ a (z • v)⟫_ℂ = ⟪z • v,ρ a (z • v)⟫_ℂ := by
      simp only [map_smul,inner_smul_left,inner_smul_right,h]
    rw [hs]
    exact hscale _ y heq
  have h : (p*σ a*p).toLinearMap = (p*ρ a*p).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪p (σ a (p x)),x⟫_ℂ = ⟪p (ρ a (p x)),x⟫_ℂ
    have hi (z : H) : ⟪p z,x⟫_ℂ = ⟪z,p x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hp.self]
    rw [hi,hi]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ)
      (hdiag (p x) (DFunLike.congr_fun hp.square x))
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x

end PureSW
end