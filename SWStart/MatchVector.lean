import SWStart.FactorReduction
import SWStart.Detection

/-! A partial isometry between the cyclic subspaces of two vectors representing the same state. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H K : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : Rep A H) (τ : Rep A K) (x : H) (y : K)

def orbitSpace : Submodule ℂ H := (LinearMap.range (cyclicMap σ x)).topologicalClosure

theorem orbit_mem (a : A) : σ a x ∈ orbitSpace σ x :=
  (LinearMap.range (cyclicMap σ x)).le_topologicalClosure ⟨a,rfl⟩

theorem orbit_ind {P : H → Prop} (hp : IsClosed {z | P z}) (ha : ∀ a, P (σ a x))
    {z : H} (hz : z ∈ orbitSpace σ x) : P z := by
  apply closure_minimal (s := range (cyclicMap σ x)) _ hp hz
  rintro _ ⟨a,rfl⟩
  exact ha a

theorem orbit_eq {z : H} (hz : z ∈ orbitSpace σ x)
    (h : ∀ a, ⟪σ a x,z⟫_ℂ = 0) : z = 0 := by
  exact inner_self_eq_zero.mp (orbit_ind σ x (P := fun v => ⟪v,z⟫_ℂ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) h hz)

theorem match_vector (he : vectorFunctional σ x = vectorFunctional τ y) :
    ∃ w : H →L[ℂ] K, (∀ z, w z ∈ orbitSpace τ y) ∧
      (∀ z, w.adjoint z ∈ orbitSpace σ x) ∧ (∀ a, w (σ a x) = τ a y) ∧
      (∀ a, w.adjoint (τ a y) = σ a x) ∧ ∀ a z, w (σ a z) = τ a (w z) := by
  let M := orbitSpace σ x
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let d : A →ₗ[ℂ] M := (cyclicMap σ x).codRestrict M (orbit_mem σ x)
  have hd : DenseRange d := by
    intro z
    rw [closure_subtype]
    apply closure_mono _ z.property
    rintro _ ⟨a,rfl⟩
    exact ⟨d a,⟨a,rfl⟩,rfl⟩
  let f := cyclicMap τ y
  have hb : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖d a‖ := by
    refine ⟨1,fun a => ?_⟩
    rw [one_mul]
    change ‖cyclicMap τ y a‖ ≤ ‖cyclicMap σ x a‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cyclic_norm,cyclic_norm,he]
  let R := f.extendOfNorm d
  have hR (a : A) : R (d a) = τ a y := LinearMap.extendOfNorm_eq hd hb a
  let p : H →L[ℂ] M := M.starProjection.codRestrict M (fun z => M.starProjection_apply_mem z)
  let w := R.comp p
  have h1 (z : H) : w z ∈ orbitSpace τ y := by
    have hc := (Submodule.isClosed_topologicalClosure (LinearMap.range f)).preimage R.continuous
    apply closure_minimal (s := range d) _ hc (hd (p z))
    rintro _ ⟨a,rfl⟩
    change R (d a) ∈ orbitSpace τ y
    rw [hR]
    exact orbit_mem _ _ _
  have h2 (z : K) : w.adjoint z ∈ M := by
    rw [← Submodule.orthogonal_orthogonal M]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    have hp : p v = 0 := by
      apply Subtype.ext
      change M.starProjection v = 0
      apply Submodule.eq_starProjection_of_mem_orthogonal (M.zero_mem)
      rwa [sub_zero]
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪R (p v),z⟫_ℂ = 0
    rw [hp,map_zero,inner_zero_left]
  have h3 (a : A) : w (σ a x) = τ a y := by
    have hp : p (σ a x) = d a :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (orbit_mem σ x a))
    change R (p _) = _
    rw [hp,hR]
  have h4 (a : A) : w.adjoint (τ a y) = σ a x := by
    apply sub_eq_zero.mp
    apply orbit_eq σ x (M.sub_mem (h2 _) (orbit_mem _ _ _))
    intro b
    rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,h3]
    have h := DFunLike.congr_fun he (star b * a)
    change ⟪x,σ (star b*a) x⟫_ℂ = ⟪y,τ (star b*a) y⟫_ℂ at h
    rw [map_mul,map_star,map_mul,map_star,mul_apply_eq_comp,mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right] at h
    exact sub_eq_zero.mpr h.symm
  refine ⟨w,h1,h2,h3,h4,?_⟩
  intro a z
  have ha : τ a (w z) ∈ orbitSpace τ y := by
    apply orbit_ind τ y (P := fun t => τ a t ∈ orbitSpace τ y)
      ((Submodule.isClosed_topologicalClosure _).preimage (τ a).continuous) _ (h1 z)
    intro b
    rw [← mul_apply_eq_comp,← map_mul]
    exact orbit_mem _ _ _
  apply sub_eq_zero.mp
  apply orbit_eq τ y ((orbitSpace τ y).sub_mem (h1 _) ha)
  intro b
  rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,h4,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left (τ a),
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    ← ContinuousLinearMap.adjoint_inner_left w,h4,sub_self]

end PureSW
end