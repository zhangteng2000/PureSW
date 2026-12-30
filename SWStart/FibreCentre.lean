import SWStart.LargeBranch

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X E I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fixed_on_image (j : X → E) (hj : Function.Injective j)
    (hc : ∀ y r, IsClosed (j ⁻¹' closedBall y r))
    (hmid : ∀ x y, ∃ z, j z = (1/2:ℝ) • j x + (1/2:ℝ) • j y)
    (hsep : IsSeparable (range j)) (hb : Bornology.IsBounded (range j))
    (T : I → X → X) (ht : ∀ i, Continuous (T i))
    (hid : ∃ i, ∀ x, T i x = x) (hm : ∀ i k, ∃ l, ∀ x, T l x = T i (T k x))
    (hv : ∀ i, ∃ k, ∀ x, T k (T i x) = x ∧ T i (T k x) = x)
    (hd : ∀ i x y, dist (j (T i x)) (j (T i y)) = dist (j x) (j y)) :
    ∃ x, ∀ i, T i x = x := by
  let P (C : Set X) := ∀ x ∈ C, ∀ y ∈ C, ∀ z, j z = (1/2:ℝ) • j x + (1/2:ℝ) • j y → z ∈ C
  have hs (F : Set (Set X)) (h : ∀ S ∈ F, P S) : P (⋂₀ F) := by
    intro x hx y hy z he
    exact mem_sInter.mpr fun S hh => h S hh x (mem_sInter.mp hx S hh) y (mem_sInter.mp hy S hh) z he
  obtain ⟨D,hD,hnD,hcD,hiD,hvD,hminD⟩ :=
    minimal_compact T univ P hs isCompact_univ univ_nonempty (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _)
  obtain ⟨K,hK,hnK,hcK,hiK,_,hminK⟩ :=
    minimal_compact T D (fun _ => True) (by simp) hcD hnD hiD trivial
  have hsub := image_subset_range j K
  let S := j '' K
  have hbS : Bornology.IsBounded S := hb.subset hsub
  by_cases h : S.Nontrivial
  · exfalso
    let d := diam S
    have hp : 0 < d := diam_pos h hbS
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcK
    let _ : Nonempty K := hnK.to_subtype
    let _ : SeparableSpace S := (hsep.mono hsub).separableSpace
    let f : K → S := fun x => ⟨j x,mem_image_of_mem j x.property⟩
    let _ : Nonempty S := ⟨f (Classical.arbitrary K)⟩
    have hcl (_ : Unit) (y : S) (r : ℝ) (_hr : 0 < r) :
        IsClosed (f ⁻¹' closedBall y r) :=
      (hc y.val r).preimage continuous_subtype_val
    obtain ⟨p,hp'⟩ := (dense_common_continuity (fun _ : Unit => f) hcl).nonempty
    have hct' := (show Continuous (fun y : S => y.val) from continuous_subtype_val).continuousAt.comp
      (hp' ())
    have hct : ContinuousAt (fun x : K => j x) p := hct'
    obtain ⟨F,v,hv',hF⟩ := minimal_cover j T ht hid hm
      (fun i => (hv i).imp (fun _ h x => (h x).1)) hd K hcK hiK
      (fun L hL h1 h2 h3 => hminK L hL h1 h2 h3 trivial) p hct (half_pos hp)
    have hmid : MidClosed j D := by
      intro x hx y hy
      obtain ⟨z,hz⟩ := hmid x y
      exact ⟨z,hvD x hx y hy z hz,hz⟩
    have hdiam (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist (j x) (j y) ≤ d :=
      dist_le_diam_of_mem hbS (mem_image_of_mem j hx) (mem_image_of_mem j hy)
    obtain ⟨z,hz,r,hr,hrd,hzr⟩ := smaller_radius j D K hmid hK hnK hp hdiam F v hv' hF
    let L := D ∩ ⋂ x ∈ K, j ⁻¹' closedBall (j x) r
    have hL : IsCompact L := hcD.inter_right (isClosed_iInter fun x => isClosed_iInter
      fun _ => hc (j x) r)
    have hiL : StableSet T L := by
      intro i x hx
      obtain ⟨k,hk⟩ := hv i
      refine ⟨hiD i hx.1,mem_iInter₂.mpr fun y hy => ?_⟩
      change dist (j (T i x)) (j y) ≤ r
      rw [← (hk y).2,show dist (j (T i x)) (j (T i (T k y))) = _ from hd i x (T k y)]
      exact mem_iInter₂.mp hx.2 (T k y) (hiK k hy)
    have hvL : P L := by
      intro x hx y hy z he
      refine ⟨hvD _ hx.1 _ hy.1 _ he,mem_iInter₂.mpr fun w hw => ?_⟩
      change j z ∈ closedBall (j w) r
      rw [he]
      exact (convex_closedBall (j w) r)
        (show j x ∈ closedBall (j w) r from mem_iInter₂.mp hx.2 w hw)
        (show j y ∈ closedBall (j w) r from mem_iInter₂.mp hy.2 w hw)
        (by norm_num) (by norm_num) (by norm_num)
    have hDL := hminD L inter_subset_left
      ⟨z,hz,mem_iInter₂.mpr (fun x hx => show j z ∈ closedBall (j x) r from hzr x hx)⟩ hL hiL hvL
    apply (not_le.mpr hrd)
    apply diam_le_of_forall_dist_le hr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact mem_iInter₂.mp (hDL (hK hx)).2 y hy
  · obtain ⟨x,hx⟩ := hnK
    refine ⟨x,fun i => ?_⟩
    apply hj
    by_contra hne
    exact h ⟨_,mem_image_of_mem j (hiK i hx),_,mem_image_of_mem j hx,hne⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {φ : B →L[ℂ] ℂ}

def fibreDist (x y : weakFibre B φ) : ℝ := dist x.val.toStrongDual y.val.toStrongDual

theorem fibre_centre (hφ : φ ∈ states B)
    (hsep : IsSeparable (WeakDual.toStrongDual '' weakFibre B φ)) :
    ∃ x : weakFibre B φ, ∀ F : weakFibre B φ → weakFibre B φ, Continuous F →
      Function.Involutive F → (∀ y z, fibreDist B (F y) (F z) ≤ fibreDist B y z) → F x = x := by
  let X := ↥(weakFibre B φ)
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (weakFibre_compact B φ)
  obtain ⟨f,hf,he⟩ := state_extension B hφ
  let _ : Nonempty X := ⟨⟨StrongDual.toWeakDual f,hf.1.le,he⟩⟩
  let j (x : X) := x.val.toStrongDual
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (WeakDual.toStrongDual.injective h)
  have hc (y : StrongDual ℂ A) (r : ℝ) : IsClosed (j ⁻¹' closedBall y r) :=
    (WeakDual.isCompact_closedBall _ _).isClosed.preimage continuous_subtype_val
  have hmid (x y : X) : ∃ z : X, j z = (1/2:ℝ) • j x+(1/2:ℝ) • j y :=
    ⟨⟨_,weakFibre_convex B φ x.property y.property (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩,rfl⟩
  have hb : Bornology.IsBounded (range j) := by
    apply (isBounded_closedBall (x := (0 : StrongDual ℂ A)) (r := 1)).subset
    rintro _ ⟨x,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact x.property.1
  have hs : IsSeparable (range j) := hsep.mono (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,x.property,rfl⟩)
  let I := {e : X ≃ₜ X // ∀ x y, dist (j (e x)) (j (e y)) = dist (j x) (j y)}
  let T (i : I) (x : X) := i.val x
  have hi (i : I) : ∃ k, ∀ x, T k (T i x) = x ∧ T i (T k x) = x := by
    have h (x y : X) : dist (j (i.val.symm x)) (j (i.val.symm y)) = dist (j x) (j y) := by
      rw [← i.property (i.val.symm x) (i.val.symm y),Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply]
    exact ⟨⟨i.val.symm,h⟩,fun x => ⟨i.val.symm_apply_apply _,i.val.apply_symm_apply _⟩⟩
  obtain ⟨x,hx⟩ := fixed_on_image j hj hc hmid hs hb T (fun i => i.val.continuous)
    ⟨⟨Homeomorph.refl _,fun _ _ => rfl⟩,fun _ => rfl⟩
    (fun i k => ⟨⟨k.val.trans i.val,fun x y => (i.property _ _).trans (k.property x y)⟩,fun _ => rfl⟩)
    hi (fun i => i.property)
  refine ⟨x,fun F hF hF' hle => ?_⟩
  let e : X ≃ₜ X := ⟨⟨F,F,hF',hF'⟩,hF,hF⟩
  have he' (y z) : fibreDist B (F y) (F z) = fibreDist B y z := by
    refine le_antisymm (hle y z) ?_
    have h := hle (F y) (F z)
    rwa [hF' y,hF' z] at h
  exact hx ⟨e,he'⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
   (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
   (τ : Rep A H) (π : Rep A K) {x : H} {y : K}

theorem match_inner (h : vectorFunctional (τ.comp B.subtype) x =
    vectorFunctional (π.comp B.subtype) y) :
    ∃ w : H →L[ℂ] K, (∀ b : B, w (τ b x) = π b y) ∧
      (∀ b : B, ∀ v, w (τ b v) = π b (w v)) ∧
      ∀ z ∈ orbitSpace (τ.comp B.subtype) x, ∀ t, ⟪w z,w t⟫_ℂ = ⟪z,t⟫_ℂ := by
  obtain ⟨w,_,_,hl,hr,hi⟩ := match_vector _ _ _ _ h
  refine ⟨w,hl,hi,?_⟩
  intro z hz t
  refine orbit_ind (τ.comp B.subtype) x (P := fun z => ⟪w z,w t⟫_ℂ = ⟪z,t⟫_ℂ)
    (isClosed_eq (w.continuous.inner continuous_const) (continuous_id.inner continuous_const)) ?_ hz
  intro a
  rw [hl,← ContinuousLinearMap.adjoint_inner_left,hr]

def sandwich (c : A) (f : A →L[ℂ] ℂ) : A →L[ℂ] ℂ where
  toFun a := f (star c*a*c)
  map_add' := by intro a b;rw [mul_add,add_mul,map_add]
  map_smul' := by intro d a;rw [mul_smul_comm,smul_mul_assoc,map_smul];rfl
  cont := f.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem sandwich_vector (c : A) (x : H) :
    sandwich c (vectorFunctional τ x) = vectorFunctional τ (τ c x) := by
  apply ContinuousLinearMap.ext
  intro a
  change ⟪x,τ (star c*a*c) x⟫_ℂ = ⟪τ c x,τ a (τ c x)⟫_ℂ
  rw [map_mul,map_mul,map_star,mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair]

theorem sandwich_le {c : A} (hc : ‖c‖ ≤ 1) (f g : A →L[ℂ] ℂ) :
    dist (sandwich c f) (sandwich c g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  have ha : ‖star c*a*c‖ ≤ ‖a‖ := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hc).trans
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  exact ((f-g).le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem fibre_transform {φ : B →L[ℂ] ℂ} (hφ : φ ∈ states B)
    (he : ∀ b : B, vectorFunctional τ x b = φ b)
    {z : H} (hz : z ∈ orbitSpace (τ.comp B.subtype) x) (hn : ‖z‖ = 1)
    (hf : ∀ b : B, vectorFunctional τ z b = φ b)
    (f : weakFibre B φ) :
    ∃ g : weakFibre B φ, ∀ c : B,
      dist (sandwich (c:A) f.val.toStrongDual) g.val.toStrongDual ≤
        (‖τ c x‖ + 1) * ‖τ c x-z‖ := by
  obtain ⟨K,_,_,_,ρ,y,hy,_⟩ := cyclic_representation (weakFibre_state B hφ f.property)
  have hh : vectorFunctional (τ.comp B.subtype) x = vectorFunctional (ρ.comp B.subtype) y := by
    apply ContinuousLinearMap.ext
    intro b
    change vectorFunctional τ x b = vectorFunctional ρ y b
    rw [he,hy]
    exact (f.property.2 b).symm
  obtain ⟨w,h₁,h₂,h₃⟩ := match_inner B τ ρ hh
  have hw (v) (hv : v ∈ orbitSpace (τ.comp B.subtype) x) : ‖w v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),h₃ _ hv]
  let g := vectorFunctional ρ (w z)
  have hm : StrongDual.toWeakDual g ∈ weakFibre B φ := by
    refine ⟨(unit_state ρ ((hw z hz).trans hn)).1.le,fun b => ?_⟩
    change ⟪w z,ρ b (w z)⟫_ℂ = φ b
    rw [← h₂,h₃ _ hz]
    exact hf b
  refine ⟨⟨_,hm⟩,fun c => ?_⟩
  change dist (sandwich (c:A) f.val.toStrongDual) (vectorFunctional ρ (w z)) ≤ _
  rw [← hy,sandwich_vector,← h₁,dist_eq_norm]
  apply (vector_perturbation ρ (NonUnitalStarAlgHom.norm_apply_le _) _ _ _ _
    (fun _ => rfl) (fun _ => rfl)).trans
  have hmem : τ c x ∈ orbitSpace (τ.comp B.subtype) x := orbit_mem _ _ c
  rw [← map_sub,hw _ hmem,hw _ hz,hw _ ((orbitSpace _ _).sub_mem hmem hz),hn]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
    {x z : H} {φ : B →L[ℂ] ℂ}

theorem step_map (hφ : φ ∈ states B) (he : ∀ b : B, vectorFunctional τ x b = φ b)
    (hn : ‖z‖ = 1) (hf : ∀ b : B, vectorFunctional τ z b = φ b)
    {b : ℕ → B} (hb : ∀ n, ‖(b n:A)‖ ≤ 1)
    (ht : Tendsto (fun n => τ (b n) x) atTop (𝓝 z)) :
    ∃ F : weakFibre B φ → weakFibre B φ, Continuous F ∧
      (∀ f g, fibreDist B (F f) (F g) ≤ fibreDist B f g) ∧
      ∀ f, Tendsto (fun n => sandwich (b n:A) f.val.toStrongDual) atTop
        (𝓝 (F f).val.toStrongDual) := by
  let X := ↥(weakFibre B φ)
  have hmem : z ∈ orbitSpace (τ.comp B.subtype) x :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
      (Eventually.of_forall fun n => orbit_mem _ _ (b n))
  choose F hF using fibre_transform B τ hφ he hmem hn hf
  let d (n : ℕ) := (‖τ (b n) x‖+1)*‖τ (b n) x-z‖
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (ht.norm.add_const 1).mul (ht.sub (tendsto_const_nhds (x := z))).norm
  have hl (f : X) : Tendsto (fun n => sandwich (b n:A) f.val.toStrongDual)
      atTop (𝓝 (F f).val.toStrongDual) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hF f (b n)) hd)
  refine ⟨F,?_,?_,hl⟩
  · apply continuous_induced_rng.mpr
    apply WeakDual.continuous_of_continuous_eval
    intro a
    let L (n : ℕ) (f : X) := f.val (star (b n:A)*a*(b n:A))
    have hv : TendstoUniformly L (fun f => (F f).val a) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      have hlim : Tendsto (fun n => d n*‖a‖) atTop (𝓝 0) := by simpa using hd.mul_const ‖a‖
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n h f
      rw [dist_comm,dist_eq_norm]
      let u := sandwich (b n:A) f.val.toStrongDual - (F f).val.toStrongDual
      have hu : ‖u‖ ≤ d n := by simpa only [dist_eq_norm] using hF f (b n)
      exact ((u.le_opNorm a).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))).trans_lt h
    exact hv.continuous (Eventually.frequently (Eventually.of_forall fun n =>
      (WeakDual.eval_continuous _).comp continuous_subtype_val))
  · intro f g
    exact le_of_tendsto ((hl f).dist (hl g))
      (Eventually.of_forall (fun n => sandwich_le (hb n) _ _))

theorem step_twice (hφ : φ ∈ states B) (he : ∀ b : B, vectorFunctional τ x b = φ b)
    (hx : ‖x‖ = 1) {b : ℕ → B} (hb : ∀ n, ‖(b n:A)‖ ≤ 1)
    (ht : Tendsto (fun n => τ (b n*b n:B) x) atTop (𝓝 x))
    (F : weakFibre B φ → weakFibre B φ)
    (hl : ∀ f : weakFibre B φ, Tendsto (fun n => sandwich (b n:A) f.val.toStrongDual) atTop
      (𝓝 (F f).val.toStrongDual)) : Function.Involutive F := by
  intro f
  have hmem : x ∈ orbitSpace (τ.comp B.subtype) x := by
    have h := orbit_mem (τ.comp B.subtype) x 1
    rwa [map_one,one_apply_eq_self] at h
  obtain ⟨g,hg⟩ := fibre_transform B τ hφ he hmem hx he f
  have heq : f.val.toStrongDual = g.val.toStrongDual := by
    have hh : dist (sandwich 1 f.val.toStrongDual) g.val.toStrongDual ≤
        (‖τ 1 x‖+1)*‖τ 1 x-x‖ := hg 1
    have hu : sandwich 1 f.val.toStrongDual = f.val.toStrongDual := by
      apply ContinuousLinearMap.ext
      intro a
      change f.val (star (1:A)*a*1) = f.val a
      rw [star_one,one_mul,mul_one]
    rw [hu,map_one,one_apply_eq_self,sub_self,norm_zero,mul_zero,dist_le_zero] at hh
    exact hh
  have hs (n) : sandwich ((b n*b n:B) : A) f.val.toStrongDual =
      sandwich (b n:A) (sandwich (b n:A) f.val.toStrongDual) := by
    apply ContinuousLinearMap.ext
    intro a
    change f.val (star ((b n:A)*b n)*a*((b n:A)*b n)) =
      f.val (star (b n:A)*(star (b n:A)*a*b n)*b n)
    rw [star_mul];simp only [mul_assoc]
  have hh : Tendsto (fun n => dist (sandwich ((b n*b n:B) : A) f.val.toStrongDual) g.val.toStrongDual)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => hg (b n*b n))
    simpa using (ht.norm.add_const 1).mul (ht.sub (tendsto_const_nhds (x := x))).norm
  have hlim : Tendsto (fun n => sandwich (b n:A) (F f).val.toStrongDual)
      atTop (𝓝 g.val.toStrongDual) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h₁ := tendsto_iff_dist_tendsto_zero.mp (hl f)
    have h₂ := h₁.add hh
    rw [zero_add] at h₂
    apply squeeze_zero (fun _ => dist_nonneg) _ h₂
    intro n
    rw [hs]
    exact (dist_triangle _ _ _).trans (add_le_add (by rw [dist_comm];exact sandwich_le (hb n) _ _) le_rfl)
  exact Subtype.ext (WeakDual.toStrongDual.injective ((tendsto_nhds_unique (hl (F f)) hlim).trans heq.symm))

end PureSW
end