import SWStart.FullSupport
import SWStart.Absorb

/-! Construct the isometric part of the polar decomposition only for injective operators, preserving commutation relations and range conditions. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem polar_injection {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p T : H →L[ℂ] H}
    (hi : Function.Injective T) (hr : p*T = T) (hc : ∀ a ∈ C, Commute T a) :
    ∃ v : H →L[ℂ] H, star v*v = 1 ∧ p*v = v ∧ ∀ a ∈ C, Commute v a := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let S := CFC.sqrt (star T*T)
  have hs : star S = S := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have he : star S*S = star T*T := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have hcomm (a) (ha : a ∈ C) : Commute S a := by
    have hstar : Commute (star T) a := by
      have hh := congrArg star (hc _ (star_mem ha)).eq
      rw [star_mul,star_mul,star_star] at hh
      exact hh.symm
    exact (hstar.mul_left (hc _ ha)).cfcₙ_nnreal NNReal.sqrt
  have hn (x) : ‖T x‖ = ‖S x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp,← mul_apply_eq_comp,he]
  have hd : DenseRange S.toLinearMap := by
    have hk : S.ker = ⊥ := by
      apply LinearMap.ker_eq_bot.mpr
      intro x y h
      apply hi
      apply sub_eq_zero.mp
      rw [← map_sub,← norm_eq_zero,hn,map_sub,show S x = S y from h,sub_self,norm_zero]
    have h := S.orthogonal_ker
    rw [hk,← ContinuousLinearMap.star_eq_adjoint,hs] at h
    intro x
    change x ∈ S.range.topologicalClosure
    rw [← h]
    apply (Submodule.mem_orthogonal _ x).mpr
    intro y hy
    have hy' : y = 0 := hy
    rw [hy',inner_zero_left]
  have hb : ∃ c : ℝ, ∀ x, ‖T.toLinearMap x‖ ≤ c * ‖S.toLinearMap x‖ :=
    ⟨1,fun x => by rw [one_mul]; exact (hn x).le⟩
  let v := T.toLinearMap.extendOfNorm S.toLinearMap
  have hv (x : H) : v (S x) = T x := LinearMap.extendOfNorm_eq hd hb x
  have hnorm (x : H) : ‖v x‖ = ‖x‖ :=
    hd.induction_on (p := fun z => ‖v z‖ = ‖z‖) x
      (isClosed_eq v.continuous.norm continuous_id.norm) (fun y => (congrArg norm (hv y)).trans (hn y))
  let u : H →ₗᵢ[ℂ] H := ⟨v.toLinearMap,hnorm⟩
  refine ⟨v,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact u.inner_map_map y x
  · apply ContinuousLinearMap.ext
    intro x
    apply hd.induction_on (p := fun z => p (v z) = v z) x
      (isClosed_eq (p.continuous.comp v.continuous) v.continuous)
    intro y
    change p (v (S y)) = v (S y)
    rw [hv]
    exact DFunLike.congr_fun hr y
  · intro a ha
    apply ContinuousLinearMap.ext
    intro x
    apply hd.induction_on (p := fun z => v (a z) = a (v z)) x
      (isClosed_eq (v.continuous.comp a.continuous) (a.continuous.comp v.continuous))
    intro y
    change v (a (S y)) = a (v (S y))
    have heq : a (S y) = S (a y) := DFunLike.congr_fun (hcomm a ha).eq.symm y
    rw [heq,hv,hv]
    exact DFunLike.congr_fun (hc a ha).eq y

end PureSW
end