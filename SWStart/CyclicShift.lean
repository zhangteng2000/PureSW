import SWStart.ShiftMean

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem invariant_compression {φ : B →L[ℂ] ℂ} (hφ : φ ∈ states B) {f : weakFibre B φ}
    (hf : FibreCentre B f) {x : H} (hx : ‖x‖ = 1)
    (he : ∀ c : B, vectorFunctional τ x c = φ c)
    (π : Rep A K) (v : H →L[ℂ] K) (hv : ∀ b ∈ B, ∀ z, v (τ b z) = π b (v z))
    (hfx : vectorFunctional π (v x) = f.val.toStrongDual)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (hi : U*U = 1)
    (hc : ∀ b ∈ B, Commute U (τ b))
    (hU : CentralizesAt B τ x U) :
    vectorFunctional π (v (U x)) = vectorFunctional π (v x) := by
  let R := commutantAlgebra (B.map τ)
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let γ : Rep R H := R.subtype
  have hm : U ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hc b hb
  have hs : star U = U := by
    calc
      star U = star U*(U*U) := by rw [hi,mul_one]
      _ = U := by rw [← mul_assoc,hu.1,one_mul]
  have hγ : vectorFunctional γ x = vectorFunctional γ (U x) := by
    ext a : 1
    have hh := hU _ (show a.val*U ∈ R from R.mul_mem a.property hm)
    change ⟪x,a.val x⟫_ℂ = ⟪U x,a.val (U x)⟫_ℂ
    rw [adj_pair,hs,← mul_apply_eq_comp a.val U,hh,mul_apply_eq_comp,← mul_apply_eq_comp U U,
      hi,one_apply_eq_self]
  obtain ⟨Z,_,_,hz₁,hz₂,hcomm⟩ := match_vector γ γ x (U x) hγ
  have hx₁ : Z x = U x := by simpa only [map_one,one_apply_eq_self] using hz₁ 1
  have hx₂ : star Z (U x) = x := by
    simpa only [map_one,one_apply_eq_self,← ContinuousLinearMap.star_eq_adjoint] using hz₂ 1
  have hZ : DoubleCommutes ((⊤ : StarSubalgebra ℂ B).map (τ.comp B.subtype)) Z := by
    intro t ht
    have hm' : t ∈ R := by
      apply commutant_iff.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact ht _ ⟨(⟨b,hb⟩ : B),by trivial,rfl⟩
    exact (show Commute Z t from ContinuousLinearMap.ext (hcomm ⟨t,hm'⟩)).symm
  obtain ⟨b,hb,ht⟩ := approach_unit (τ.comp B.subtype) hZ hx₁ hx₂
  change Tendsto (fun n => τ (b n) x) atTop (𝓝 (U x)) at ht
  have hu' (c : B) : vectorFunctional τ (U x) c = φ c := by
    change ⟪U x,τ c (U x)⟫_ℂ = _
    rw [← mul_apply_eq_comp,← (hc _ c.property).eq,mul_apply_eq_comp,unitary_inner hu]
    exact he c
  obtain ⟨F,hF,hF',hl⟩ := step_map B τ hφ he ((unitary_preserves_norm hu x).trans hx) hu' hb ht
  have ht' : Tendsto (fun n => τ (b n*b n:B) x) atTop (𝓝 x) := by
    have hh : Tendsto (fun n => τ (b n) (U x)) atTop (𝓝 x) := by
      have hv := (U.continuous.tendsto _).comp ht
      rw [← mul_apply_eq_comp,hi,one_apply_eq_self] at hv
      apply hv.congr'
      exact Eventually.of_forall (fun n => DFunLike.congr_fun (hc _ (b n).property).eq x)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (tendsto_iff_dist_tendsto_zero.mp ht).add (tendsto_iff_dist_tendsto_zero.mp hh)
    rw [zero_add] at h
    apply squeeze_zero (fun _ => dist_nonneg) _ h
    intro n
    change dist (τ ((b n:A)*b n) x) x ≤ _
    rw [map_mul,mul_apply_eq_comp]
    apply (dist_triangle _ (τ (b n) (U x)) _).trans
    apply add_le_add _ le_rfl
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact ((τ (b n)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (hb n)))
  have hFe := hf _ hF (step_twice B τ hφ he hx hb ht' F hl) hF'
  have hh := hl f
  rw [hFe,← hfx] at hh
  simp_rw [sandwich_vector] at hh
  have ht₁ : Tendsto (fun n => π (b n) (v x)) atTop (𝓝 (v (U x))) := by
    apply ((v.continuous.tendsto _).comp ht).congr'
    exact Eventually.of_forall fun n => hv _ (b n).property _
  refine tendsto_nhds_unique ?_ hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => vector_perturbation π
    (NonUnitalStarAlgHom.norm_apply_le _) (π (b n) (v x)) (v (U x)) _ _
      (fun _ => rfl) (fun _ => rfl))
  simpa using (ht₁.norm.add_const ‖v (U x)‖).mul (ht₁.sub (tendsto_const_nhds (x := v (U x)))).norm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem cyclic_commute {x : H} (hcy : ∀ y, y ∈ orbitSpace (τ.comp B.subtype) x)
    (π : Rep A K) (v : H →L[ℂ] K) (hv : ∀ b ∈ B, ∀ z, v (τ b z) = π b (v z))
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ b ∈ B, Commute U (τ b))
    (hfix : vectorFunctional π (v (U x)) = vectorFunctional π (v x)) (a : A) :
    Commute U (v.adjoint.comp ((π a).comp v)) := by
  let F := v.adjoint.comp ((π a).comp v)
  have he (b c : B) :
      ⟪U (τ b x),F (U (τ c x))⟫_ℂ = ⟪τ b x,F (τ c x)⟫_ℂ := by
    have hh := DFunLike.congr_fun hfix (star (b:A)*(a*(c:A)))
    rw [vector_at,vector_at] at hh
    simp only [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at hh
    rw [← mul_apply_eq_comp U (τ b),(hc b b.property).eq,mul_apply_eq_comp,
      ← mul_apply_eq_comp U (τ c),(hc c c.property).eq,mul_apply_eq_comp]
    simp only [F,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      hv _ b.property,hv _ c.property]
    exact hh
  have hall (y z : H) : ⟪U y,F (U z)⟫_ℂ = ⟪y,F z⟫_ℂ := by
    apply orbit_ind (τ.comp B.subtype) x
      (P := fun t => ⟪U t,F (U z)⟫_ℂ = ⟪t,F z⟫_ℂ)
      (isClosed_eq (U.continuous.inner continuous_const)
        (continuous_id.inner continuous_const)) _ (hcy y)
    intro b
    exact orbit_ind (τ.comp B.subtype) x
      (P := fun t => ⟪U (τ b x),F (U t)⟫_ℂ = ⟪τ b x,F t⟫_ℂ)
      (isClosed_eq (continuous_const.inner (F.continuous.comp U.continuous))
        (continuous_const.inner F.continuous)) (he b) (hcy z)
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro y
  have h := (unitary_inner hu (star U y) (F z)).trans (hall (star U y) z).symm
  rw [← mul_apply_eq_comp U (star U),hu.2,one_apply_eq_self] at h
  exact h

theorem retract_from_shift [SeparableSpace H] [SeparableSpace A] {x : H} (hx : ‖x‖ = 1)
    (hcy : ∀ y, y ∈ orbitSpace (τ.comp B.subtype) x)
    (hsmall : SmallFiber B τ)
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hfactor : FactorImage (B.map τ))
    {S : Set (H →L[ℂ] H)} (hs : ShiftGeneration B τ S)
    (hS : ∀ p ∈ S, star p = p ∧ p*p = p ∧ p ∈ commutantAlgebra (B.map τ) ∧
      CentralizesAt B τ x p) : HasRetraction B τ := by
  let φ := restrictState B (vectorFunctional τ x)
  have hφ : φ ∈ states B := restrict_mem_states B (unit_state τ hx)
  have hsub : WeakDual.toStrongDual '' weakFibre B φ ⊆ vectorSet B (copiesRep τ) := by
    rintro _ ⟨f,hf,rfl⟩
    exact all_vector_extensions B τ hsep hfactor hx (weakFibre_state B hφ hf) hf.2
  obtain ⟨f,hf⟩ := fibre_centre B hφ ((show IsSeparable (vectorSet B (copiesRep τ)) from hsmall).mono hsub)
  obtain ⟨π,he,y,hy⟩ := hsub ⟨_,f.property,rfl⟩
  have hm : vectorFunctional (τ.comp B.subtype) x = vectorFunctional (π.comp B.subtype) y := by
    ext b : 1
    change φ b = vectorFunctional π y b
    rw [← hy];exact (f.property.2 b).symm
  obtain ⟨v,hl,hi,hn⟩ := match_inner B τ π hm
  have hv (b) (hb : b ∈ B) (z) : v (τ b z) = π b (v z) := hi ⟨b,hb⟩ z
  have hvx : v x = y := by
    have e := hl 1
    change v (τ 1 x) = π 1 y at e
    simpa only [map_one,one_apply_eq_self] using e
  have hv' : ‖v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    have h := congrArg (fun t : ℂ => RCLike.re t) (hn z (hcy z) z)
    simp only [inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg z]
  let G : A →ₗ[ℂ] (H →L[ℂ] H) := {
    toFun := fun a => v.adjoint.comp ((π a).comp v)
    map_add' := fun a b => ContinuousLinearMap.ext fun z => by
      simp only [map_add,ContinuousLinearMap.comp_apply,add_apply]
    map_smul' := fun c a => ContinuousLinearMap.ext fun z => by
      simp only [map_smul,ContinuousLinearMap.comp_apply,smul_apply,RingHom.id_apply] }
  have hG (a) : ‖G a‖ ≤ ‖a‖ := by
    apply (v.adjoint.opNorm_comp_le ((π a).comp v)).trans
    have had : ‖v.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map];exact hv'
    apply (mul_le_of_le_one_left (norm_nonneg _) had).trans
    exact ((π a).opNorm_comp_le v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv').trans (NonUnitalStarAlgHom.norm_apply_le _ _))
  let F := G.mkContinuous 1 (fun a => by rw [one_mul];exact hG a)
  apply shifted_mean B τ hs F hG
  · intro b hb
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro u
    change ⟪u,v.adjoint (π b (v z))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,← hv b hb,hn u (hcy u)]
  intro a p hp
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hS p hp
  let U := 1-p-p
  have hus : star U = U := by unfold U;rw [star_sub,star_sub,hp₁,star_one]
  have hui : U*U = 1 := by
    simp only [U,sub_mul,mul_sub,one_mul,mul_one,hp₂]
    abel
  have hu : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [hus,hui],by rw [hus,hui]⟩
  have hc (b) (hb : b ∈ B) : Commute U (τ b) := by
    have hh : Commute p (τ b) := commutant_iff.mp hp₃ _ ⟨b,hb,rfl⟩
    exact ((Commute.one_left _).sub_left hh).sub_left hh
  have hU : CentralizesAt B τ x U := by
    intro T hT
    simp only [U,sub_apply,one_apply_eq_self,map_sub,inner_sub_right,hp₄ T hT]
  have hfix := invariant_compression B τ hφ (f := f) hf hx (fun _ => rfl) π v hv
    (by rw [hvx];exact hy.symm) hu hui hc hU
  have hu' : Commute U (F a) := cyclic_commute B τ hcy π v hv hu hc hfix a
  have hh := hu'.eq
  simp only [U,sub_mul,mul_sub,one_mul,mul_one] at hh
  change p*F a = F a*p
  rw [sub_sub,sub_sub,sub_right_inj] at hh
  apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
  change (2:ℂ) • (p*F a) = (2:ℂ) • (F a*p)
  simpa only [two_smul ℂ] using hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (σ : Rep A H)

/-- For a cyclic vector of the restriction, projections centralizing its vector state and an isometry satisfy the generation condition. -/
def CyclicShift [IsClosed (B : Set A)] : Prop :=
  ∃ x : H, ‖x‖ = 1 ∧ (∀ y, y ∈ orbitSpace (σ.comp B.subtype) x) ∧
    ∃ S, ShiftGeneration B σ S ∧ ∀ p ∈ S, star p = p ∧ p*p = p ∧
      p ∈ commutantAlgebra (B.map σ) ∧ CentralizesAt B σ x p

theorem exclude_cyclic_shift [IsClosed (B : Set A)] (hin : FactorInputs B σ) :
    ¬ CyclicShift B (copiesRep σ) := by
  let _ : SeparableSpace H := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  let _ : SeparableSpace A := hin.2.1
  have hf := hin.2.2.2.2.2.2.1
  obtain ⟨y,hy⟩ := hin.2.2.2.2.1
  rintro ⟨x,hx,hc,S,hs,hS⟩
  have hsm := small_copies B σ hf hy (forced_small B σ hin)
  obtain ⟨F,hF,hb,hd⟩ := retract_from_shift B _ hx hc hsm hin.2.2.1
    (copies_factor B hf) hs hS
  exact retract_rigidity B _ hin.2.2.1 F hF hb hd (proper_copies B σ hin.2.2.2.2.2.1)

/-- The three cases ruled out directly by the preceding proofs are independent of NoTraceStep. -/
theorem remaining_obstruction [IsClosed (B : Set A)] (hin : FactorInputs B σ) :
    (∀ x : Copies H, ‖x‖ = 1 → ¬ TracialCorner B (copiesRep σ) x) ∧
    (¬ CyclicShift B (copiesRep σ)) ∧
    ∃ z : Xset B (copiesRep σ),
      (∀ x, ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep σ) w) x) z) ∧
      (HomogeneousStates B (copiesRep σ) →
        ∀ x, ‖x‖ = 1 → ¬ CentralizingFamily B (copiesRep σ) (extRep B (copiesRep σ) z) x) := by
  obtain ⟨⟨z,hz⟩,_,_⟩ := small_fiber_factors B hin (forced_small B σ hin)
  exact ⟨exclude_trace_corner B σ hin,exclude_cyclic_shift B σ hin,z,hz,
    fun h x hx => no_centralizing_family B σ hin h hx (hz x)⟩

end PureSW
end