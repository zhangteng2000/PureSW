import SWStart.Between
import SWStart.TwoSteps

/-! Matrix entries transfer the bicommutant condition. Compression then yields a linear contraction. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem amplify_commutation (T : Copies H →L[ℂ] Copies H) (S : H →L[ℂ] H)
    (D : Set (H →L[ℂ] H)) (h : ∀ t ∈ D, Commute T (repeatOp t))
    (hd : ∀ M : H →L[ℂ] H, (∀ t ∈ D, Commute M t) → Commute M S) :
    Commute T (repeatOp S) := by
  apply copies_ext
  intro j x
  apply lp.ext
  funext i
  let M := (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
    (T.comp (slot j).toContinuousLinearMap)
  have hm (v : H) : M v = T (slot j v) i := slot_adjoint i _
  have hc : Commute M S := by
    apply hd
    intro t ht
    apply ContinuousLinearMap.ext
    intro z
    change M (t z) = t (M z)
    rw [hm,hm,← repeat_slot,← mul_apply_eq_comp,(h _ ht).eq,mul_apply_eq_comp,repeat_apply]
  change T (repeatOp S (slot j x)) i = repeatOp S (T (slot j x)) i
  rw [repeat_slot,repeat_apply,← hm,← hm]
  exact DFunLike.congr_fun hc.eq x

theorem retract_of_corner [Nontrivial H] (B : StarSubalgebra ℂ A) (τ : Rep A H)
    {v : H →L[ℂ] H} (hv : star v*v = 1) (hc : ∀ b ∈ B, Commute v (τ b))
    (hr : ∀ T : H →L[ℂ] H, (∀ b ∈ B, Commute T (τ b)) → Commute T (v*star v) →
      ∀ a, Commute T (v*star v*τ a*(v*star v))) :
    HasRetraction B τ := by
  let L : A →ₗ[ℂ] (H →L[ℂ] H) := {
    toFun := fun a => star v*τ a*v
    map_add' := by intro a b; rw [map_add,mul_add,add_mul]
    map_smul' := by intro c a; rw [map_smul,mul_smul_comm,smul_mul_assoc]; rfl }
  have hnorm (a : A) : ‖L a‖ ≤ 1 * ‖a‖ := by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hv1 : ‖star v‖ ≤ 1 := by
      rw [norm_star]
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [sq,← CStarRing.norm_star_mul_self,hv,one_pow]
      exact norm_one.le
    change ‖star v (τ a (v x))‖ ≤ _
    have he := (star v).le_opNorm (τ a (v x))
    apply he.trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hv1).trans
    have h' := (τ a).le_opNorm (v x)
    rw [iso_norm_apply hv] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _))
  refine ⟨L.mkContinuous 1 hnorm,LinearMap.mkContinuous_norm_le _ zero_le_one _,?_,?_⟩
  · intro b hb
    change star v*τ b*v = τ b
    rw [mul_assoc,← (hc b hb).eq,← mul_assoc,hv,one_mul]
  · intro a T ht
    have hc' (b : A) (hb : b ∈ B) : Commute (star v) (τ b) := by
      have he := congrArg star (hc (star b) (star_mem hb)).eq
      rw [star_mul,star_mul,map_star,star_star] at he
      exact he.symm
    have ht' (b) (hb : b ∈ B) : Commute (v*T*star v) (τ b) :=
      ((hc b hb).mul_left (ht _ ⟨b,hb,rfl⟩)).mul_left (hc' b hb)
    have hq : Commute (v*T*star v) (v*star v) := by
      show v*T*star v*(v*star v) = v*star v*(v*T*star v)
      simp only [mul_assoc]
      rw [← mul_assoc (star v) v,hv,one_mul,← mul_assoc (star v) v,hv,one_mul]
    have he := congrArg (fun Z => star v*Z*v) (hr _ ht' hq a).eq
    change T*(star v*τ a*v) = star v*τ a*v*T
    simp only [mul_assoc] at he ⊢
    have hvv (x : H →L[ℂ] H) : star v * (v*x) = x := by rw [← mul_assoc,hv,one_mul]
    simp only [hvv,hv,mul_one] at he
    exact he

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem proper_along (B : StarSubalgebra ℂ A) (σ : Rep A H) (π : Rep A K)
    (U : H ≃ₗᵢ[ℂ] K) (he : ∀ a z, U (σ a z) = π a (U z))
    (hp : ProperRestriction B σ) : ProperRestriction B π := by
  obtain ⟨a,h⟩ := hp
  refine ⟨a,fun hπ => h ?_⟩
  intro T ht
  let M := U.conjStarAlgEquiv T
  have hm (x : H) : M (U x) = U (T x) := by
    change U (T (U.symm (U x))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hm' : Commute M (π a) := by
    apply hπ
    rintro _ ⟨b,hb,rfl⟩
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := U.surjective z
    change M (π b (U x)) = π b (M (U x))
    rw [hm,← he,← he,hm,← mul_apply_eq_comp T,(show Commute T (σ b) from ht _ ⟨b,hb,rfl⟩).eq,mul_apply_eq_comp]
  apply ContinuousLinearMap.ext
  intro x
  apply U.injective
  change U (T (σ a x)) = U (σ a (T x))
  rw [← hm,he,he,← hm,← mul_apply_eq_comp,hm'.eq,mul_apply_eq_comp]

theorem proper_copies (B : StarSubalgebra ℂ A) (σ : Rep A H)
    (hp : ProperRestriction B σ) : ProperRestriction B (copiesRep σ) := by
  obtain ⟨a,h⟩ := hp
  refine ⟨a,fun hπ => h ?_⟩
  intro T ht
  have hc : Commute (repeatOp T) (copiesRep σ a) := by
    apply hπ
    rintro _ ⟨b,hb,rfl⟩
    exact (ht _ ⟨b,hb,rfl⟩).map (diagonalEmbed H)
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun hc.eq (slot 0 x)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,copies_slot,repeat_slot,repeat_slot,copies_slot] at he
  exact (slot 0 : H →ₗᵢ[ℂ] Copies H).injective he

end PureSW
end