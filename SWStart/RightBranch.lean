import SWStart.RightTrace

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {φ : B →L[ℂ] ℂ} (τ : Rep A H) {x : H}

def FibreCentre (f : weakFibre B φ) : Prop :=
  ∀ F : weakFibre B φ → weakFibre B φ, Continuous F → Function.Involutive F →
    (∀ y z, fibreDist B (F y) (F z) ≤ fibreDist B y z) → F f = f

theorem fixed_reflection (hφ : φ ∈ states B) {f : weakFibre B φ} (hf : FibreCentre B f)
    (hx : ‖x‖ = 1) (hfx : vectorFunctional τ x = f.val.toStrongDual)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (hi : U*U = 1)
    (hc : ∀ b ∈ B, Commute U (τ b))
    {b : ℕ → B} (hb : ∀ n, ‖(b n:A)‖ ≤ 1)
    (ht : Tendsto (fun n => τ (b n) x) atTop (𝓝 (U x))) :
    vectorFunctional τ (U x) = vectorFunctional τ x := by
  have he (c : B) : vectorFunctional τ x c = φ c := by rw [hfx];exact f.property.2 c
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
  refine tendsto_nhds_unique ?_ hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => vector_perturbation τ
    (NonUnitalStarAlgHom.norm_apply_le _) (τ (b n) x) (U x) _ _ (fun _ => rfl) (fun _ => rfl))
  simpa using (ht.norm.add_const ‖U x‖).mul (ht.sub (tendsto_const_nhds (x := U x))).norm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
   (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (σ : Rep A K) (τ : Rep A H)

theorem right_corner {φ : B →L[ℂ] ℂ} (hφ : φ ∈ states B)
    {f : weakFibre B φ} (hf : FibreCentre B f)
    {x : K} (h : RightTrace B σ x) {y : H} (hn : ‖y‖ = 1)
    (hfx : vectorFunctional τ y = f.val.toStrongDual)
    (he : vectorFunctional (τ.comp B.subtype) y = vectorFunctional (σ.comp B.subtype) x)
    {q : H →L[ℂ] H} (hs : star q = q) (hy : q y = y)
    (ho : ∀ v, q v ∈ orbitSpace (τ.comp B.subtype) y) : CornerRange B τ q := by
  let S := insert q (B.map τ : Set (H →L[ℂ] H))
  have hsS : ∀ t ∈ S, star t ∈ S := by
    rintro _ (rfl|ht)
    · exact Or.inl hs
    · exact Or.inr (star_mem (show _ ∈ B.map τ from ht))
  intro Z hZ hz a
  apply Commute.symm
  apply commute_of_projections S hsS
  swap
  · rintro _ (rfl|⟨b,hb,rfl⟩)
    · exact hz
    · exact hZ b hb
  intro T hT hI ht
  have htB (b) (hb : b ∈ B) : Commute T (τ b) := ht _ (Or.inr ⟨b,hb,rfl⟩)
  have hqt := ht _ (Or.inl rfl)
  have h1 : T y ∈ orbitSpace (τ.comp B.subtype) y := by
    have he : q (T y) = T y := by rw [← mul_apply_eq_comp,hqt.eq.symm,mul_apply_eq_comp,hy]
    have hh := ho (T y)
    rwa [he] at hh
  let U := 1-T-T
  have hus : star U = U := by unfold U;rw [star_sub,star_sub,hT,star_one]
  have hui : U*U = 1 := by
    simp only [U,sub_mul,mul_sub,one_mul,mul_one,hI]
    abel
  have hu : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [hus,hui],by rw [hus,hui]⟩
  have hc (b) (hb : b ∈ B) : Commute U (τ b) :=
    ((Commute.one_left _).sub_left (htB _ hb)).sub_left (htB _ hb)
  have hv : U y ∈ orbitSpace (τ.comp B.subtype) y := by
    have hmem := orbit_mem (τ.comp B.subtype) y 1
    rw [map_one,one_apply_eq_self] at hmem
    unfold U
    rw [sub_apply,sub_apply,one_apply_eq_self]
    exact (orbitSpace _ _).sub_mem ((orbitSpace _ _).sub_mem hmem h1) h1
  have hr : vectorFunctional (τ.comp B.subtype) (U y) = vectorFunctional (τ.comp B.subtype) y := by
    apply ContinuousLinearMap.ext
    intro b
    change ⟪U y,τ b (U y)⟫_ℂ = ⟪y,τ b y⟫_ℂ
    rw [← mul_apply_eq_comp,← (hc _ b.property).eq,mul_apply_eq_comp,unitary_inner hu]
  obtain ⟨b,hb,ht'⟩ := transport_approach B σ τ h he hv hr
  have hfix := fixed_reflection B τ hφ hf hn hfx hu hui hc hb ht'
  have hmove (d : A) : ⟪T y,τ d y⟫_ℂ = ⟪y,τ d (T y)⟫_ℂ := by
    have hh : ⟪U y,τ d (U (U y))⟫_ℂ = ⟪y,τ d (U y)⟫_ℂ := by
      apply orbit_ind (τ.comp B.subtype) y
        (P := fun z => ⟪U y,τ d (U z)⟫_ℂ = ⟪y,τ d z⟫_ℂ)
        (isClosed_eq (continuous_const.inner ((τ d).continuous.comp U.continuous))
          (continuous_const.inner (τ d).continuous)) _ hv
      intro b
      change ⟪U y,τ d (U (τ b y))⟫_ℂ = ⟪y,τ d (τ b y)⟫_ℂ
      rw [← mul_apply_eq_comp U,(hc _ b.property).eq,mul_apply_eq_comp,
        ← mul_apply_eq_comp (τ d),← mul_apply_eq_comp (τ d),← map_mul]
      exact DFunLike.congr_fun hfix _
    rw [← mul_apply_eq_comp U U,hui,one_apply_eq_self] at hh
    simp only [U,sub_apply,one_apply_eq_self,map_sub,inner_sub_left,inner_sub_right] at hh
    linear_combination -(1/2 : ℂ) * hh
  have ha (b c : B) :
      ⟪τ b y,τ a (T (τ c y))⟫_ℂ = ⟪τ b y,T (τ a (τ c y))⟫_ℂ := by
    have hh := hmove (star (b:A)*(a*(c:A)))
    simp only [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at hh
    rw [← mul_apply_eq_comp T (τ c),(htB c c.property).eq,mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left T,← ContinuousLinearMap.star_eq_adjoint,hT,
      ← mul_apply_eq_comp T (τ b),(htB b b.property).eq,mul_apply_eq_comp]
    exact hh.symm
  have h2 (v w : H) : ⟪q v,τ a (T (q w))⟫_ℂ = ⟪q v,T (τ a (q w))⟫_ℂ := by
    apply orbit_ind (τ.comp B.subtype) y
      (P := fun z => ⟪z,τ a (T (q w))⟫_ℂ = ⟪z,T (τ a (q w))⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      _ (ho v)
    intro b
    apply orbit_ind (τ.comp B.subtype) y
      (P := fun z => ⟪τ b y,τ a (T z)⟫_ℂ = ⟪τ b y,T (τ a z)⟫_ℂ)
      (isClosed_eq (continuous_const.inner ((τ a).continuous.comp T.continuous))
        (continuous_const.inner (T.continuous.comp (τ a).continuous))) (ha b) (ho w)
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [mul_assoc _ q T,← hqt.eq,← mul_assoc T (q*τ a) q,← mul_assoc T q,hqt.eq]
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left q,← ContinuousLinearMap.adjoint_inner_left q,
    ← ContinuousLinearMap.star_eq_adjoint,hs]
  rw [← mul_apply_eq_comp q T,← hqt.eq,mul_apply_eq_comp]
  exact h2 v w

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u
variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
    [SeparableSpace H]

theorem corner_retract (hf : FactorImage (B.map τ)) {y : H} (hy : ‖y‖ = 1)
    {q : H →L[ℂ] H} (hR : CornerRange B τ q) (hq : TraceCorner B τ y q) :
    HasRetraction B (copiesRep τ) := by
  have h0 : q ≠ 0 := by
    intro hz
    have he := hq.fix
    rw [hz,zero_apply,eq_comm] at he
    simp [he] at hy
  have hqB : ∀ a ∈ B.map τ, Commute q a := by
    rintro _ ⟨b,hb,rfl⟩
    exact hq.comm _ hb
  obtain ⟨v,hv,hv',hvb⟩ := copies_full hf hqB hq.self hq.square h0
  have hu : ‖slot 0 y‖ = 1 := ((slot 0).norm_map y).trans hy
  let _ : Nontrivial (Copies H) := ⟨slot 0 y,0,norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩
  apply retract_of_corner B (copiesRep τ) hv (fun b hb => hvb _ ⟨b,hb,rfl⟩)
  rw [hv']
  intro T ht htq a
  let S := insert q (B.map τ : Set (H →L[ℂ] H))
  have hS : ∀ t ∈ S, Commute T (repeatOp t) := by
    rintro _ (rfl|⟨b,hb,rfl⟩)
    · exact htq
    · exact ht b hb
  have h' := amplify_commutation T (q*τ a*q) S hS
    (fun M hM => hR M (fun b hb => hM _ (Or.inr ⟨b,hb,rfl⟩)) (hM q (Or.inl rfl)) a)
  change Commute T (diagonalEmbed H (q*τ a*q)) at h'
  rw [map_mul,map_mul] at h'
  exact h'


theorem small_right_rigidity [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map τ)) (hs : SmallFiber B τ)
    {x : H} (hx : ‖x‖ = 1) (hr : RightTrace B τ x) :
    ¬ ProperRestriction B τ := by
  let φ := restrictState B (vectorFunctional τ x)
  have hφ : φ ∈ states B := restrict_mem_states B (unit_state τ hx)
  have hsub : WeakDual.toStrongDual '' weakFibre B φ ⊆ vectorSet B (copiesRep τ) := by
    rintro _ ⟨f,hf',rfl⟩
    exact all_vector_extensions B τ hsep hf hx (weakFibre_state B hφ hf') hf'.2
  obtain ⟨f,hf'⟩ := fibre_centre B hφ ((show IsSeparable (vectorSet B (copiesRep τ)) from hs).mono hsub)
  obtain ⟨K,_,_,_,_,σ,y,hy,he,hσ,⟨U,hu⟩,q,hq⟩ :=
    matching_representation B τ hsep hf hx (weakFibre_state B hφ f.property) f.property.2
  have he' : vectorFunctional (σ.comp B.subtype) y = vectorFunctional (τ.comp B.subtype) x := by
    apply ContinuousLinearMap.ext
    intro b
    change vectorFunctional σ y b = φ b
    rw [he]
    exact f.property.2 b
  have hR := right_corner B τ σ hφ (f := f) hf' hr hy he he' hq.self hq.fix hq.range
  exact no_proper_via_copies B σ hsep (corner_retract B σ hσ hy hR hq) τ U hu

omit [SeparableSpace H] in
theorem exclude_right (hin : FactorInputs B τ) (hs : SmallFiber B τ)
    (x : Copies H) (hx : ‖x‖ = 1) : ¬ RightTrace B (copiesRep τ) x := by
  obtain ⟨hB,hA,hsep,hH,⟨y,hy⟩,hp,hf,_⟩ := hin
  let _ : SeparableSpace A := hA
  let _ : SeparableSpace (Copies H) := copies_separable
  intro hr
  exact small_right_rigidity B _ hsep (copies_factor B hf) (small_copies B τ hf hy hs)
    hx hr (proper_copies B τ hp)

end PureSW
end