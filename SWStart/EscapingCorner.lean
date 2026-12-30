import SWStart.NormPoint

/-! A vector functional outside the given coefficient closure yields a nonzero corner admitting no nonzero intertwiner from the original representation. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

def normalPart (ρ : Rep A H) (W : Submodule ℂ (A →L[ℂ] ℂ)) : Submodule ℂ H where
  carrier := {y | ∀ x, repCoefficient ρ x y ∈ W}
  zero_mem' := by
    intro x
    have he : repCoefficient ρ x 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,ρ a 0⟫_ℂ = 0
      rw [map_zero,inner_zero_right]
    rw [he]
    exact W.zero_mem
  add_mem' := by
    intro y z hy hz x
    have he : repCoefficient ρ x (y+z) = repCoefficient ρ x y + repCoefficient ρ x z := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,ρ a (y+z)⟫_ℂ = ⟪x,ρ a y⟫_ℂ + ⟪x,ρ a z⟫_ℂ
      rw [map_add,inner_add_right]
    rw [he]
    exact W.add_mem (hy x) (hz x)
  smul_mem' := by
    intro c y hy x
    have he : repCoefficient ρ x (c • y) = c • repCoefficient ρ x y := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,ρ a (c • y)⟫_ℂ = c • ⟪x,ρ a y⟫_ℂ
      rw [map_smul,inner_smul_right,smul_eq_mul]
    rw [he]
    exact W.smul_mem _ (hy x)

/-- Use the subspace spanned by the ranges of all intertwiners from the original representation. -/
def interRange {m : ℕ} (π : Fin m → Rep A H) (ρ : Rep A H) : Set H :=
  {y | ∃ i, ∃ T : H →L[ℂ] H, (∀ a, T*π i a = ρ a*T) ∧ ∃ x, T x = y}

theorem escaping_corner [SeparableSpace H] (B : StarSubalgebra ℂ A) (σ : Rep A H)
    (h : ¬ IsSeparable (vectorSet B σ)) {m : ℕ} (π : Fin m → Rep A H) :
    ∃ (ρ : Rep A H) (q : H →L[ℂ] H), ExtendsOn B σ ρ ∧
      star q = q ∧ q*q = q ∧ q ≠ 0 ∧ (∀ a, Commute q (ρ a)) ∧
      ∀ i, ∀ T : H →L[ℂ] H, (∀ a, T*π i a = ρ a*T) → q*T = 0 := by
  let S := ⋃ i, range (fun p : H × H => repCoefficient (π i) p.1 p.2)
  let W := (Submodule.span ℂ S).topologicalClosure
  have hs : IsSeparable S := IsSeparable.iUnion fun i => isSeparable_range (coefficient_cont (π i))
  have hw : IsSeparable (W : Set (A →L[ℂ] ℂ)) := hs.span.closure
  have hne : ¬ vectorSet B σ ⊆ (W : Set (A →L[ℂ] ℂ)) := fun hle => h (hw.mono hle)
  obtain ⟨_,⟨ρ,he,x,rfl⟩,hx⟩ := not_subset.mp hne
  let M := Submodule.span ℂ (interRange π ρ)
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  have hsub : M ≤ normalPart ρ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,T,ht,v,rfl⟩ z
    have heq : repCoefficient ρ z (T v) = repCoefficient (π i) (star T z) v := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪z,ρ a (T v)⟫_ℂ = ⟪star T z,π i a v⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
        ← mul_apply_eq_comp,← mul_apply_eq_comp,ht]
    rw [heq]
    apply (Submodule.span ℂ S).le_topologicalClosure
    exact Submodule.subset_span (mem_iUnion.mpr ⟨i,⟨(star T z,v),rfl⟩⟩)
  have hx' : x ∉ K := by
    intro hxK
    apply hx
    have hclosed : IsClosed {y | repCoefficient ρ x y ∈ W} :=
      (Submodule.isClosed_topologicalClosure _).preimage
        ((coefficient_cont ρ).comp (continuous_const.prodMk continuous_id))
    have hh := closure_minimal (s := (M : Set H))
      (show (M : Set H) ⊆ {y | repCoefficient ρ x y ∈ W} from fun _ hy => hsub hy x)
      hclosed hxK
    change vectorFunctional ρ x ∈ W
    have heq : vectorFunctional ρ x = repCoefficient ρ x x := ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact hh
  have inv (a : A) : MapsTo (ρ a) (K : Set H) K := by
    have hs' : MapsTo (ρ a) (interRange π ρ) (interRange π ρ) := by
      rintro _ ⟨i,T,ht,v,rfl⟩
      exact ⟨i,T,ht,π i a v,DFunLike.congr_fun (ht a) v⟩
    have hm : MapsTo (ρ a) (M : Set H) M := by
      intro v hv
      change v ∈ Submodule.span ℂ (interRange π ρ) at hv
      induction hv using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (hs' hv)
      | zero => rw [map_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
    exact hm.closure (ρ a).continuous
  let p := K.starProjection
  have hp : IsStarProjection p := isStarProjection_starProjection
  refine ⟨ρ,1-p,he,by rw [star_sub,star_one,hp.2.star_eq],
    by rw [sub_mul,one_mul,mul_sub,mul_one,show p*p=p from hp.1,sub_self,sub_zero],?_,?_,?_⟩
  · intro h0
    apply hx'
    apply Submodule.starProjection_eq_self_iff.mp
    exact DFunLike.congr_fun (sub_eq_zero.mp h0).symm x
  · intro a
    apply (Commute.one_left _).sub_left
    apply ContinuousLinearMap.ext
    intro z
    change K.starProjection (ρ a z) = ρ a (K.starProjection z)
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv a (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    have ht := (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal z) _ (inv (star a) hy)
    rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  · intro i T ht
    rw [sub_mul,one_mul,sub_eq_zero]
    apply Eq.symm
    apply ContinuousLinearMap.ext
    intro v
    apply Submodule.starProjection_eq_self_iff.mpr
    exact M.le_topologicalClosure (Submodule.subset_span ⟨i,T,ht,v,rfl⟩)

end PureSW
end