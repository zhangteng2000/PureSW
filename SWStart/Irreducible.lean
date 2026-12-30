import SWStart.Vectors
import SWStart.Norming
import Mathlib.Analysis.Normed.Operator.Extend

/-! Irreducibility under restriction in §2, expressed in terms of a scalar commutant.
The proof uses dominated GNS vector functionals, intertwiners and polarization. -/
noncomputable section
open Set
open scoped InnerProductSpace ComplexOrder
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ScalarCommutant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set A) : Prop :=
  ∀ T : H →L[ℂ] H, (∀ a ∈ S, Commute T (π a)) → ∃ c : ℂ, T = c • 1

def cyclicMap (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (w : H) : A →ₗ[ℂ] H where
  toFun a := π a w
  map_add' := by intro a b; rw [map_add π,add_apply]
  map_smul' := by intro z a; rw [map_smul,smul_apply]; rfl

theorem cyclic_of_scalar (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hi : ScalarCommutant π univ)
    {v : H} (hv : v ≠ 0) : DenseRange (cyclicMap π v) := by
  let T := LinearMap.range (cyclicMap π v)
  let K := T.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure T).completeSpace_coe
  have hk (a : A) : MapsTo (π a) (K : Set H) (K : Set H) := by
    have hm : MapsTo (π a) (T : Set H) (T : Set H) := by
      rintro _ ⟨b,rfl⟩
      refine ⟨a*b,?_⟩
      change π (a*b) v = π a (π b v)
      rw [map_mul,mul_apply_eq_comp]
    exact hm.closure (π a).continuous
  have hv' : v ∈ K := by
    apply T.le_topologicalClosure
    refine ⟨1,?_⟩
    change π 1 v = _
    rw [map_one,one_apply_eq_self]
  have hcom (a : A) : Commute K.starProjection (π a) := by
    apply ContinuousLinearMap.ext
    intro z
    change K.starProjection (π a z) = π a (K.starProjection z)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hk a (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    have ht := (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal z) _ (hk (star a) hy)
    rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  obtain ⟨c,hc⟩ := hi _ (fun a _ => hcom a)
  have hone : c = 1 := by
    have he := (Submodule.starProjection_eq_self_iff).mpr hv'
    rw [hc,smul_apply,one_apply_eq_self] at he
    exact (smul_left_injective ℂ hv) (he.trans (one_smul ℂ v).symm)
  rw [hone,one_smul] at hc
  intro z
  change z ∈ (K : Set H)
  apply Submodule.starProjection_eq_self_iff.mp
  rw [hc,one_apply_eq_self]

/-- Realize a state of a unital algebra as a GNS vector state. -/
theorem state_representation {f : A →L[ℂ] ℂ} (hf : f ∈ states A) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (w : K),
      vectorFunctional σ w = f := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone f := by
    apply (monotone_iff_map_nonneg f).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hf.2 b
  let t : A →ₚ[ℂ] ℂ := ⟨f.toLinearMap,hm⟩
  let w : t.GNS := t.toPreGNS 1
  refine ⟨t.GNS,inferInstance,inferInstance,inferInstance,t.gnsStarAlgHom,w,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change ⟪(t.toPreGNS 1 : t.GNS),t.gnsNonUnitalStarAlgHom x (t.toPreGNS 1)⟫_ℂ = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,UniformSpace.Completion.inner_coe]
  change f (star 1 * (x * 1)) = f x
  rw [star_one,one_mul,mul_one]

theorem cyclic_norm (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (x : A) :
    ‖cyclicMap π v x‖^2 = (vectorFunctional π v (star x*x)).re := by
  change ‖π x v‖^2 = (⟪v,π (star x*x) v⟫_ℂ).re
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Domination gives an intertwiner. -/
theorem intertwiner_of_domination
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (v : H) (w : K)
    (hd : DenseRange (cyclicMap π v)) {a : ℝ} (ha : 0 < a)
    (hb : ∀ x : A, a * (vectorFunctional σ w (star x*x)).re ≤
      (vectorFunctional π v (star x*x)).re) :
    ∃ T : H →L[ℂ] K, T v = w ∧ ∀ b : A, T.comp (π b) = (σ b).comp T := by
  let e := cyclicMap π v
  let f := cyclicMap σ w
  have hbound : ∃ C : ℝ, ∀ x : A, ‖f x‖ ≤ C * ‖e x‖ := by
    refine ⟨(Real.sqrt a)⁻¹, fun x => ?_⟩
    rw [le_inv_mul_iff₀ (Real.sqrt_pos_of_pos ha)]
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    dsimp only [e,f]
    rw [mul_pow,Real.sq_sqrt ha.le,cyclic_norm,cyclic_norm]
    exact hb x
  let T := f.extendOfNorm e
  have hT (x : A) : T (π x v) = σ x w := LinearMap.extendOfNorm_eq hd hbound x
  refine ⟨T,by simpa only [map_one,one_apply_eq_self] using hT 1,?_⟩
  intro b
  apply ContinuousLinearMap.ext
  intro z
  have hcl : IsClosed {t : H | T (π b t) = σ b (T t)} :=
    isClosed_eq (T.continuous.comp (π b).continuous) ((σ b).continuous.comp T.continuous)
  apply closure_minimal (s := range (cyclicMap π v)) _ hcl (hd z)
  rintro _ ⟨x,rfl⟩
  change T (π b (π x v)) = σ b (T (π x v))
  rw [hT]
  simpa only [map_mul,mul_apply_eq_comp] using hT (b*x)

theorem scalar_intertwiner_states
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hi : ScalarCommutant π univ) (v : H) (w : K)
    (hv : vectorFunctional π v ∈ states A) (hw : vectorFunctional σ w ∈ states A)
    (T : H →L[ℂ] K) (hT : T v = w) (ht : ∀ b : A, T.comp (π b) = (σ b).comp T) :
    vectorFunctional σ w = vectorFunctional π v := by
  have hadj (b : A) : T.adjoint.comp (σ b) = (π b).comp T.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (ht (star b))
    rw [map_star,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_adjoint] at h
    exact h.symm
  have hcomm (b : A) : Commute (T.adjoint.comp T) (π b) := by
    change (T.adjoint.comp T).comp (π b) = (π b).comp (T.adjoint.comp T)
    rw [ContinuousLinearMap.comp_assoc,ht,← ContinuousLinearMap.comp_assoc,hadj,
      ContinuousLinearMap.comp_assoc]
  obtain ⟨c,hc⟩ := hi _ (fun b _ => hcomm b)
  have he (x : A) : vectorFunctional σ w x = c * vectorFunctional π v x := by
    change ⟪w,σ x w⟫_ℂ = c * ⟪v,π x v⟫_ℂ
    rw [← hT]
    have hx : σ x (T v) = T (π x v) := DFunLike.congr_fun (ht x).symm v
    have hx' : T.adjoint (T (π x v)) = c • (π x v) := DFunLike.congr_fun hc (π x v)
    rw [hx,← ContinuousLinearMap.adjoint_inner_right,hx',inner_smul_right]
  have hc' := he 1
  rw [state_apply_one hw,state_apply_one hv,mul_one] at hc'
  exact ContinuousLinearMap.ext fun x => (he x).trans (by rw [← hc',one_mul])

theorem pure_vector_of_scalar (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hi : ScalarCommutant π univ)
    {v : H} (hv : ‖v‖ = 1) : vectorFunctional π v ∈ pureStates A := by
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hvS := vector_state π hv'
  rw [hv,one_pow,inv_one,one_smul] at hvS
  refine ⟨hvS,?_⟩
  rintro M hM N hN ⟨a,b,ha,hb,_,he⟩
  obtain ⟨K,ik,jk,kk,σ,w,hw⟩ := state_representation hM
  let _ : NormedAddCommGroup K := ik
  let _ : InnerProductSpace ℂ K := jk
  let _ : CompleteSpace K := kk
  have hdom (x : A) : a * (vectorFunctional σ w (star x*x)).re ≤
      (vectorFunctional π v (star x*x)).re := by
    rw [hw,← he,add_apply,smul_apply,smul_apply,Complex.add_re,Complex.smul_re,Complex.smul_re]
    exact le_add_of_nonneg_right (mul_nonneg hb.le (Complex.nonneg_iff.mp (hN.2 _)).1)
  obtain ⟨T,ht,ht'⟩ := intertwiner_of_domination π σ v w (cyclic_of_scalar π hi hv') ha hdom
  exact hw.symm.trans (scalar_intertwiner_states π σ hi v w hvS (by rwa [hw]) T ht ht')

end PureSW
end