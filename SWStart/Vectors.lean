import SWStart.Pairs
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Linarith

/-! Orthogonal decompositions of pure vector states and simultaneous approximation for two distinct pure states. -/
noncomputable section
open Set TopologicalSpace Metric
open scoped InnerProductSpace ComplexOrder
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorFunctional (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (w : H) : A →L[ℂ] ℂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let t : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => ⟪w,π a w⟫_ℂ
      map_add' := by intro a b; rw [map_add,add_apply,inner_add_right]
      map_smul' := by intro c a; rw [map_smul,smul_apply,inner_smul_right]; rfl }
  have ht : Monotone t := by
    apply (monotone_iff_map_nonneg t).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    change 0 ≤ ⟪w,π (star b * b) w⟫_ℂ
    rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.nonneg_iff]
  let q : A →ₚ[ℂ] ℂ := ⟨t,ht⟩
  exact { t with cont := map_continuous q }

theorem vectorFunctional_one (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (w : H) :
    vectorFunctional π w 1 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪w,π 1 w⟫_ℂ = _
  rw [map_one,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
  simp

theorem vectorFunctional_norm (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (w : H) :
    ‖vectorFunctional π w‖ = ‖w‖ ^ 2 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone (vectorFunctional π w) := by
    apply (monotone_iff_map_nonneg (vectorFunctional π w)).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    change 0 ≤ ⟪w,π (star b * b) w⟫_ℂ
    rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.nonneg_iff]
  exact Complex.ofReal_injective
    ((ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hm).trans (vectorFunctional_one π w))

theorem vector_state (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {w : H} (hw : w ≠ 0) :
    (‖w‖ ^ 2)⁻¹ • vectorFunctional π w ∈ states A := by
  have hp : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  apply state_of_contracting_unital
  · rw [norm_smul,vectorFunctional_norm,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  · rw [smul_apply,vectorFunctional_one,Complex.real_smul,
      ← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one]

/-- Each nonzero reducing component of a pure vector state gives the same state after normalization. -/
theorem pure_vector_split (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {f : A →L[ℂ] ℂ}
    (hf : f ∈ pureStates A) {w z : H} (hw : w ≠ 0)
    (he : vectorFunctional π w + vectorFunctional π z = f) :
    (‖w‖ ^ 2)⁻¹ • vectorFunctional π w = f := by
  by_cases hz : z = 0
  · subst z
    have h0 : vectorFunctional π 0 = 0 := by
      ext a
      change ⟪(0:H),π a 0⟫_ℂ = 0
      simp
    rw [h0,add_zero] at he
    have hn := vectorFunctional_norm π w
    rw [he,hf.1.1] at hn
    rw [← hn,inv_one,one_smul,he]
  have ha : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  have hb : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  have hsum := DFunLike.congr_fun he 1
  rw [add_apply,vectorFunctional_one,vectorFunctional_one,
    state_apply_one hf.1,← Complex.ofReal_add,← Complex.ofReal_one] at hsum
  apply hf.2 (vector_state π hw) (vector_state π hz)
  refine ⟨_,_,ha,hb,Complex.ofReal_injective hsum,?_⟩
  rw [smul_smul,smul_smul,mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ hb.ne',
    one_smul,one_smul,he]


/-- Use a diagonal orbit to approximate vectors for two distinct pure vector states simultaneously. -/
theorem vector_in_diagonal_closure (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v u : H)
    (hf : vectorFunctional π v ∈ pureStates A) (hg : vectorFunctional π u ∈ pureStates A)
    (hne : vectorFunctional π v ≠ vectorFunctional π u) :
    v ∈ closure (range fun a : A => π a (v+u)) := by
  let L : A →ₗ[ℂ] H :=
    { toFun := fun a => π a (v+u)
      map_add' := by intro a b; rw [map_add π,add_apply]
      map_smul' := by intro r a; rw [map_smul,smul_apply]; rfl }
  let T := LinearMap.range L
  let K := T.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure T).completeSpace_coe
  have hk (a : A) : MapsTo (π a) (K : Set H) (K : Set H) := by
    have hm : MapsTo (π a) (T : Set H) (T : Set H) := by
      rintro _ ⟨b,rfl⟩
      refine ⟨a*b,?_⟩
      change π (a*b) (v+u) = π a (π b (v+u))
      rw [map_mul,mul_apply_eq_comp]
    exact hm.closure (π a).continuous
  have hvu : v+u ∈ K := by
    apply T.le_topologicalClosure
    refine ⟨1,?_⟩
    change π 1 (v+u) = _
    rw [map_one,one_apply_eq_self]
  let z := K.starProjection v
  let w := v - z
  have hz : z ∈ K := K.starProjection_apply_mem v
  have hw : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have split (x y t : H) (hy : y ∈ K) (ht : t ∈ Kᗮ) (hx : x = t + y) :
      vectorFunctional π t + vectorFunctional π y = vectorFunctional π x := by
    have he (a : A) : ⟪t,π a y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' K t).mp ht _ (hk a hy)
    have he' (a : A) : ⟪y,π a t⟫_ℂ = 0 := by
      have h := (Submodule.mem_orthogonal K t).mp ht _ (hk (star a) hy)
      rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at h
      exact h
    apply ContinuousLinearMap.ext
    intro a
    change ⟪t,π a t⟫_ℂ + ⟪y,π a y⟫_ℂ = ⟪x,π a x⟫_ℂ
    rw [hx,map_add,inner_add_left,inner_add_right,inner_add_right,he,he',add_zero,zero_add]
  change v ∈ (K : Set H)
  by_contra hn
  have hw' : w ≠ 0 := fun he => hn ((sub_eq_zero.mp he : v = z).symm ▸ hz)
  have hv := pure_vector_split π hf hw' (split v z w hz hw (sub_add_cancel v z).symm)
  have hy : u = -w + (v+u-z) := by dsimp [w]; abel
  have hu := pure_vector_split π hg (neg_ne_zero.mpr hw')
    (split u (v+u-z) (-w) (K.sub_mem hvu hz) (Kᗮ.neg_mem hw) hy)
  have he : vectorFunctional π (-w) = vectorFunctional π w := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪-w,π a (-w)⟫_ℂ = ⟪w,π a w⟫_ℂ
    rw [map_neg,inner_neg_left,inner_neg_right,neg_neg]
  rw [norm_neg,he] at hu
  exact hne (hv.symm.trans hu)

/-- Make both the mean-square error for the first state and the mean-square norm for the second arbitrarily small.
    The element c need not be self-adjoint or satisfy a uniform norm bound. -/
theorem pure_selector {f g : A →L[ℂ] ℂ} (hf : f ∈ pureStates A)
    (hg : g ∈ pureStates A) (hne : f ≠ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : A, Real.sqrt ‖f (star (1-c) * (1-c))‖ < ε ∧
      Real.sqrt ‖g (star c * c)‖ < ε := by
  let _ : PartialOrder (A × A) := CStarAlgebra.spectralOrder (A × A)
  let _ : StarOrderedRing (A × A) := CStarAlgebra.spectralOrderedRing (A × A)
  let l : (A × A) →ₗ[ℂ] ℂ := (f.toLinearMap.comp (LinearMap.fst ℂ A A)) +
    (g.toLinearMap.comp (LinearMap.snd ℂ A A))
  have hm : Monotone l := by
    apply (monotone_iff_map_nonneg l).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact add_nonneg (hf.1.2 b.1) (hg.1.2 b.2)
  let t : (A × A) →ₚ[ℂ] ℂ := ⟨l,hm⟩
  let d (x : A × A) : t.GNS := (t.toPreGNS x : t.GNS)
  let π := t.gnsStarAlgHom.comp (diagHom A)
  have happ (a : A) (x : A × A) : π a (d x) = d (a*x.1,a*x.2) := by
    change t.gnsNonUnitalStarAlgHom (a,a) (t.toPreGNS x) = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    rfl
  have hinner (x y : A × A) : ⟪d x,d y⟫_ℂ =
      f (star x.1 * y.1) + g (star x.2 * y.2) := by
    unfold d
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have h1 : vectorFunctional π (d (1,0)) = f := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪d (1,0), π a (d (1,0))⟫_ℂ = _
    rw [happ,hinner]
    simp
  have h2 : vectorFunctional π (d (0,1)) = g := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪d (0,1), π a (d (0,1))⟫_ℂ = _
    rw [happ,hinner]
    simp
  have hc := vector_in_diagonal_closure π (d (1,0)) (d (0,1))
    (by rwa [h1]) (by rwa [h2]) (by rwa [h1,h2])
  obtain ⟨_,⟨c,rfl⟩,hlt⟩ := Metric.mem_closure_iff.mp hc ε hε
  have hsum : d (1,0) + d (0,1) = d (1,1) := by
    unfold d
    rw [← UniformSpace.Completion.coe_add,← map_add]
    simp
  have hsub : d (1,0) - d (c,c) = d (1-c,-c) := by
    unfold d
    rw [← UniformSpace.Completion.coe_sub,← map_sub]
    simp
  rw [dist_eq_norm,hsum] at hlt
  change ‖d (1,0) - π c (d (1,1))‖ < ε at hlt
  rw [happ] at hlt
  change ‖d (1,0) - d (c*1,c*1)‖ < ε at hlt
  rw [mul_one,hsub] at hlt
  have he : ‖d (1-c,-c)‖ ^ 2 =
      ‖f (star (1-c)*(1-c))‖ + ‖g (star c*c)‖ := by
    have h := hinner (1-c,-c) (1-c,-c)
    rw [inner_self_eq_norm_sq_to_K] at h
    change (‖d (1-c,-c)‖ : ℂ) ^ 2 = f (star (1-c)*(1-c)) + g (star (-c)*(-c)) at h
    rw [star_neg,neg_mul_neg,← Complex.ofReal_pow, Complex.eq_coe_norm_of_nonneg
      (hf.1.2 (1-c)),Complex.eq_coe_norm_of_nonneg (hg.1.2 c),← Complex.ofReal_add] at h
    exact Complex.ofReal_injective h
  have hlt2 := pow_lt_pow_left₀ hlt (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [he] at hlt2
  exact ⟨c,(Real.sqrt_lt (norm_nonneg _) hε.le).mpr
    ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt hlt2),
    (Real.sqrt_lt (norm_nonneg _) hε.le).mpr
    ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt hlt2)⟩

end PureSW
end