import SWStart.Envelope

/-! The GNS representation of a pure state is irreducible. Together with Restriction.lean, this direction strengthens pure-state separation
    to purity of every restricted pure state and uniqueness of its extension among all states. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace ComplexOrder
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cyclic_representation {f : A →L[ℂ] ℂ} (hf : f ∈ states A) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (w : K),
      vectorFunctional σ w = f ∧ DenseRange (cyclicMap σ w) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone f := by
    apply (monotone_iff_map_nonneg f).2
    intro a ha
    obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hf.2 b
  let t : A →ₚ[ℂ] ℂ := ⟨f.toLinearMap,hm⟩
  let w : t.GNS := t.toPreGNS 1
  refine ⟨t.GNS,inferInstance,inferInstance,inferInstance,t.gnsStarAlgHom,w,?_,?_⟩
  swap
  · intro x
    have h : Set.range (fun b : t.PreGNS => (b : t.GNS)) ⊆
        Set.range (cyclicMap t.gnsStarAlgHom w) := by
      rintro _ ⟨b,rfl⟩
      refine ⟨t.ofPreGNS b,?_⟩
      change t.gnsNonUnitalStarAlgHom (t.ofPreGNS b) (t.toPreGNS 1) = _
      rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
      change (t.toPreGNS (t.ofPreGNS b * 1) : t.GNS) = (b : t.GNS)
      rw [mul_one]
      rfl
    exact closure_mono h (UniformSpace.Completion.denseRange_coe x)
  apply ContinuousLinearMap.ext
  intro x
  change ⟪(t.toPreGNS 1 : t.GNS),t.gnsNonUnitalStarAlgHom x (t.toPreGNS 1)⟫_ℂ = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,UniformSpace.Completion.inner_coe]
  change f (star 1 * (x * 1)) = f x
  rw [star_one,one_mul,mul_one]


/-- A self-adjoint perturbation relatively bounded by a pure state and vanishing at the identity must be zero. -/
theorem pure_no_variation {f g : A →L[ℂ] ℂ} (hf : f ∈ pureStates A)
    (h1 : g 1 = 0) (hr : ∀ a : A, (g (star a*a)).im = 0)
    {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ a : A, ‖g (star a*a)‖ ≤ M * (f (star a*a)).re) : g = 0 := by
  let c := (M + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  let h := c • g
  have hz : h 1 = 0 := by change c • g 1 = 0; rw [h1,smul_zero]
  have hpos (a : A) : ‖h (star a*a)‖ ≤ (f (star a*a)).re := by
    change ‖c • g (star a*a)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    apply (inv_mul_le_iff₀ (by positivity : 0 < M+1)).mpr
    rw [add_mul,one_mul]
    exact (hb a).trans (le_add_of_nonneg_right (Complex.nonneg_iff.mp (hf.1.2 a)).1)
  have him (a : A) : (h (star a*a)).im = 0 := by
    change (c • g (star a*a)).im = 0
    rw [Complex.smul_im,hr,smul_zero]
  have hplus : f+h ∈ states A := by
    apply state_of_positive_unital
    · intro a
      rw [add_apply,Complex.nonneg_iff,Complex.add_re,Complex.add_im,him,add_zero]
      have ht := (Complex.abs_re_le_norm _).trans (hpos a)
      exact ⟨by linarith [(abs_le.mp ht).1],(Complex.nonneg_iff.mp (hf.1.2 a)).2⟩
    · rw [add_apply,state_apply_one hf.1,hz,add_zero]
  have hminus : f-h ∈ states A := by
    apply state_of_positive_unital
    · intro a
      change 0 ≤ f (star a*a) - h (star a*a)
      rw [Complex.nonneg_iff,Complex.sub_re,Complex.sub_im,him,sub_zero]
      exact ⟨sub_nonneg.mpr ((Complex.re_le_norm _).trans (hpos a)),
        (Complex.nonneg_iff.mp (hf.1.2 a)).2⟩
    · change f 1 - h 1 = 1
      rw [state_apply_one hf.1,hz,sub_zero]
  have he : f+h = f := by
    apply hf.2 hplus hminus
    refine ⟨(2:ℝ)⁻¹,(2:ℝ)⁻¹,by norm_num,by norm_num,by norm_num,?_⟩
    apply ContinuousLinearMap.ext
    intro a
    change (2:ℝ)⁻¹ • (f a + h a) + (2:ℝ)⁻¹ • (f a - h a) = f a
    rw [← smul_add,show f a + h a + (f a - h a) = f a + f a by abel,← two_smul ℝ (f a),
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hzero : c • g = 0 := add_eq_left.mp he
  exact (smul_eq_zero.mp hzero).resolve_left hc.ne'

theorem centered_scalar (π : Rep A H) {v : H}
    (hd : DenseRange (cyclicMap π v)) (hf : vectorFunctional π v ∈ pureStates A)
    (T : H →L[ℂ] H) (hsa : star T = T) (hc : ∀ a : A, Commute T (π a))
    (h0 : ⟪v,T v⟫_ℂ = 0) : T = 0 := by
  let S : A →ₗ[ℂ] ℂ := ((innerSL ℂ v).toLinearMap.comp T.toLinearMap).comp (cyclicMap π v)
  have hbound (a : A) : ‖S a‖ ≤ (‖v‖ * ‖T‖ * ‖v‖) * ‖a‖ := by
    change ‖⟪v,T (π a v)⟫_ℂ‖ ≤ _
    have hh : ‖π a v‖ ≤ ‖a‖ * ‖v‖ := ((π a).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg _))
    apply (norm_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) (norm_nonneg v)).trans
    apply le_of_eq
    ring
  let g := S.mkContinuous (‖v‖ * ‖T‖ * ‖v‖) hbound
  have hg1 : g 1 = 0 := by
    change ⟪v,T (π 1 v)⟫_ℂ = 0
    rw [map_one,one_apply_eq_self,h0]
  have hsq (a : A) : g (star a * a) = ⟪π a v,T (π a v)⟫_ℂ := by
    change ⟪v,T (π (star a*a) v)⟫_ℂ = _
    rw [map_mul,mul_apply_eq_comp]
    have ht : T (π (star a) (π a v)) = π (star a) (T (π a v)) :=
      DFunLike.congr_fun (hc (star a)).eq _
    rw [ht,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hreal (a : A) : (g (star a*a)).im = 0 := by
    rw [hsq]
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,hsa]
  have hdom (a : A) : ‖g (star a*a)‖ ≤ ‖T‖ * (vectorFunctional π v (star a*a)).re := by
    rw [hsq,← cyclic_norm]
    change _ ≤ ‖T‖ * ‖π a v‖^2
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (T.le_opNorm _) (norm_nonneg _)).trans (by apply le_of_eq; ring))
  have hg := pure_no_variation hf hg1 hreal (norm_nonneg T) hdom
  have htv : T v = 0 := by
    apply ext_inner_right ℂ
    intro x
    rw [inner_zero_left]
    apply hd.induction_on (p := fun y => ⟪T v,y⟫_ℂ = 0) x
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    intro a
    change ⟪T v,π a v⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,hsa]
    exact DFunLike.congr_fun hg a
  apply ContinuousLinearMap.ext
  intro x
  apply hd.induction_on (p := fun y => T y = (0:H)) x
    (isClosed_eq T.continuous continuous_const)
  intro a
  have ht : T (π a v) = π a (T v) := DFunLike.congr_fun (hc a).eq v
  rw [htv,map_zero] at ht
  exact ht

theorem scalar_selfadjoint (π : Rep A H) {v : H}
    (hd : DenseRange (cyclicMap π v)) (hf : vectorFunctional π v ∈ pureStates A)
    (T : H →L[ℂ] H) (hsa : star T = T) (hc : ∀ a : A, Commute T (π a)) :
    ∃ c : ℂ, T = c • 1 := by
  let c := ⟪v,T v⟫_ℂ
  have hreal : star c = c := by
    change star ⟪v,T v⟫_ℂ = ⟪v,T v⟫_ℂ
    rw [Complex.star_def,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,hsa]
  refine ⟨c,sub_eq_zero.mp (centered_scalar π hd hf (T - c • 1) ?_ ?_ ?_)⟩
  · rw [star_sub,star_smul,hsa,hreal,star_one]
  · intro a
    show (T - c • 1) * π a = π a * (T - c • 1)
    rw [sub_mul,mul_sub,(hc a).eq,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  · have hv := state_apply_one hf.1
    change ⟪v,π 1 v⟫_ℂ = 1 at hv
    rw [map_one,one_apply_eq_self] at hv
    change ⟪v,T v - c • v⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right,hv,mul_one]
    exact sub_self _

open scoped ComplexStarModule in
theorem scalar_of_pure_vector (π : Rep A H) {v : H}
    (hd : DenseRange (cyclicMap π v)) (hf : vectorFunctional π v ∈ pureStates A) :
    ScalarCommutant π univ := by
  intro T hT
  let C := StarSubalgebra.centralizer ℂ (Set.range π)
  have hTC : T ∈ C := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨b,rfl⟩
    exact ⟨(hT b (mem_univ _)).eq.symm,
      by rw [← map_star]; exact (hT _ (mem_univ _)).eq.symm⟩
  let t : C := ⟨T,hTC⟩
  have hpart (S : selfAdjoint C) : ∃ c : ℂ, (S.val : H →L[ℂ] H) = c • 1 := by
    apply scalar_selfadjoint π hd hf _
    · exact congrArg (fun x : C => (x : H →L[ℂ] H)) S.property.star_eq
    · intro a
      exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp S.val.property _ ⟨a,rfl⟩).1.symm
  obtain ⟨r,hr⟩ := hpart (ℜ t)
  obtain ⟨s,hs⟩ := hpart (ℑ t)
  have ht := congrArg (fun x : C => (x : H →L[ℂ] H)) (realPart_add_I_smul_imaginaryPart t)
  change (ℜ t).val.val + Complex.I • (ℑ t).val.val = T at ht
  refine ⟨r + Complex.I * s,?_⟩
  rw [← ht,hr,hs,smul_smul,add_smul]

theorem pure_restriction (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {f : A →L[ℂ] ℂ} (hf : f ∈ pureStates A) : restrictState B f ∈ pureStates B := by
  obtain ⟨K,_,_,_,π,v,he,hd⟩ := cyclic_representation hf.1
  subst f
  have hi := irreducible_restriction π B hsep (scalar_of_pure_vector π hd hf)
  let τ : Rep B K := π.comp B.subtype
  have ht : ScalarCommutant τ univ := by
    intro T hT
    exact hi T (fun b hb => hT ⟨b,hb⟩ (mem_univ _))
  have hv : ‖v‖ = 1 := by
    have h := (vectorFunctional_norm π v).symm.trans hf.1.1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  exact pure_vector_of_scalar τ ht hv

/-- The values of a pure state on B determine it uniquely among all states. -/
theorem pure_vs_state (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {f g : A →L[ℂ] ℂ} (hf : f ∈ pureStates A) (hg : g ∈ states A)
    (he : ∀ b ∈ B, f b = g b) : f = g :=
  unique_extension B hsep (pure_restriction B hsep hf) hf.1 hg
    (fun _ => rfl) (fun b => (he b b.property).symm)

end PureSW
end