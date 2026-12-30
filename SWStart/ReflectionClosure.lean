import SWStart.ReflectionMeans

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (π : Rep A H)

def pointLoss (f : A → H →L[ℂ] H) (p : A × H) : ℝ :=
  ‖π p.1 p.2‖^2 - 2 * (⟪π p.1 p.2,f p.1 p.2⟫_ℂ).re +
    (⟪p.2,f (star p.1*p.1) p.2⟫_ℂ).re

theorem pointLoss_rep (ρ : Rep A H) (p : A × H) :
    pointLoss π ρ p = ‖π p.1 p.2 - ρ p.1 p.2‖^2 := by
  rw [pointLoss,norm_sub_sq (𝕜 := ℂ),map_mul,map_star,mul_apply_eq_comp,← adj_pair,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem pointLoss_mid (f g : A → H →L[ℂ] H) (p : A × H) :
    pointLoss π (fun a => (1/2 : ℂ) • (f a+g a)) p =
      (pointLoss π f p + pointLoss π g p)/2 := by
  simp only [pointLoss,smul_apply,add_apply,
    inner_smul_right,inner_add_right,Complex.mul_re,Complex.add_re]
  norm_num
  ring

theorem choose_atom (S : Finset (A × H)) {Y : Rep A H → Prop}
    {f : A → H →L[ℂ] H} (h : Blends Y f) :
    ∃ ρ, Y ρ ∧ (∑ p ∈ S, pointLoss π ρ p) ≤ ∑ p ∈ S, pointLoss π f p := by
  induction h with
  | atom ρ h => exact ⟨ρ,h,le_rfl⟩
  | @mid f g _ _ ih jh =>
    simp_rw [pointLoss_mid]
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    obtain ⟨ρ,hρ,hr⟩ := ih
    obtain ⟨σ,hσ,hs⟩ := jh
    rcases le_total (∑ p ∈ S, pointLoss π f p) (∑ p ∈ S, pointLoss π g p) with h|h
    · exact ⟨ρ,hρ,by linarith⟩
    · exact ⟨σ,hσ,by linarith⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (π : Rep A H)

theorem approximate_atom {Y : Rep A H → Prop}
    {G : ℕ → A → H →L[ℂ] H} (hG : ∀ n, Blends Y (G n))
    (ht : ∀ a x y, Tendsto (fun n => ⟪x,G n a y⟫_ℂ) alongNat (𝓝 ⟪x,π a y⟫_ℂ))
    (S : Finset (A × H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, Y ρ ∧ ∀ p ∈ S, ‖π p.1 p.2 - ρ p.1 p.2‖ < ε := by
  have hp (p : A × H) : Tendsto (fun n => pointLoss π (G n) p) alongNat (𝓝 (pointLoss π π p)) := by
    unfold pointLoss
    exact (tendsto_const_nhds.sub
      (((Complex.continuous_re.tendsto _).comp (ht p.1 (π p.1 p.2) p.2)).const_mul 2)).add
        ((Complex.continuous_re.tendsto _).comp (ht _ p.2 p.2))
  have hh := tendsto_finsetSum S (fun p _ => hp p)
  have h0 : (∑ p ∈ S, pointLoss π π p) = 0 := by simp [pointLoss_rep]
  rw [h0] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
  obtain ⟨ρ,hr,hs⟩ := choose_atom π S (hG n)
  refine ⟨ρ,hr,fun p h => ?_⟩
  have hl : pointLoss π ρ p ≤ ∑ p ∈ S, pointLoss π ρ p :=
    Finset.single_le_sum (f := pointLoss π ρ) (fun i _ => by rw [pointLoss_rep]; positivity) h
  rw [pointLoss_rep] at hl
  have hlt : ‖π p.1 p.2 - ρ p.1 p.2‖^2 < ε^2 := hl.trans_lt (hs.trans_lt hn)
  nlinarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)
theorem extRep_tendsto_net {ι : Type*} [Preorder ι] {z : ι → Xset B ρ} {w : Xset B ρ}
    (hs : ∀ a x, Tendsto (fun n => extRep B ρ (z n) a x) atTop (𝓝 (extRep B ρ w a x))) :
    Tendsto z atTop (𝓝 w) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  let c : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he (t : Xset B ρ) : (t.val.val a).val p =
      (star c)⁻¹ * ⟪extRep B ρ t a p.1,p.2⟫_ℂ := by
    rw [extRep_eq]
    change _ = (star c)⁻¹ * ⟪c • ballOp (t.val.val a) p.1,p.2⟫_ℂ
    rw [inner_smul_left,ballOp_inner]
    change _ = (star c)⁻¹ * (star c * _)
    rw [inv_mul_cancel_left₀ (star_ne_zero.mpr hc)]
  change Tendsto (fun n => ((z n).val.val a).val p) atTop (𝓝 ((w.val.val a).val p))
  simp_rw [he]
  exact ((hs a p.1).inner (tendsto_const_nhds (x := p.2)) (𝕜 := ℂ)).const_mul _


theorem blend_closure {Y : Rep A H → Prop} (he : ∀ π, Y π → ExtendsOn B ρ π)
    {z : Xset B ρ} {G : ℕ → A → H →L[ℂ] H} (hG : ∀ n, Blends Y (G n))
    (ht : ∀ a x y, Tendsto (fun n => ⟪x,G n a y⟫_ℂ) alongNat
      (𝓝 ⟪x,extRep B ρ z a y⟫_ℂ)) :
    z ∈ closure {w : Xset B ρ | Y (extRep B ρ w)} := by
  classical
  let ι := Finset (A × H) × ℕ
  let e (i : ι) : ℝ := 1 / (i.2+1 : ℝ)
  have hi (i : ι) : ∃ w : Xset B ρ, Y (extRep B ρ w) ∧
      ∀ p ∈ i.1, ‖extRep B ρ z p.1 p.2 - extRep B ρ w p.1 p.2‖ < e i := by
    obtain ⟨π,hπ,h⟩ := approximate_atom _ hG ht i.1 (show 0 < e i by unfold e; positivity)
    obtain ⟨w,rfl⟩ := extRep_surjective B ρ π (he π hπ)
    exact ⟨w,hπ,h⟩
  choose w hw h using hi
  have hs : Tendsto (fun i : ι => i.2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop ((∅,n) : ι)] with i hi
    exact hi.2
  have hl : Tendsto e atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  have hwz : Tendsto w atTop (𝓝 z) := by
    apply extRep_tendsto_net
    intro a x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ hl
    filter_upwards [eventually_ge_atTop (({(a,x)},0) : ι)] with i hi
    rw [norm_sub_rev]
    exact (h i (a,x) (hi.1 (Finset.mem_singleton_self _))).le
  exact mem_closure_of_tendsto hwz (Eventually.of_forall hw)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)

theorem conjugate_vector_reflection (π : Rep A H) (x : H)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (hus : star U = U) :
    vectorFunctional (conjugateRep π U hu) x = vectorFunctional π (U x) := by
  ext a : 1
  change ⟪x,(U * π a * star U) x⟫_ℂ = ⟪U x,π a (U x)⟫_ℂ
  rw [mul_apply_eq_comp,mul_apply_eq_comp,adj_pair U,hus]

theorem centralizing_diagonal_unique [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {z : Xset B τ} {x : H}
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    (hd : CentralizingDiagonal B τ (extRep B τ z) x)
    (σ : Rep A H) (hσ : ExtendsOn B τ σ) :
    vectorFunctional σ x = vectorFunctional (extRep B τ z) x := by
  obtain ⟨D,hm,hc,hmax,m,p,hp,hcent⟩ := hd
  let π := extRep B τ z
  have hπ : ExtendsOn B τ π := extRep_fix B τ z
  by_contra hne
  let r := dist (vectorFunctional σ x) (vectorFunctional π x)
  have hr : 0 < r := dist_pos.mpr hne
  let Y (ρ : Rep A H) := ExtendsOn B τ ρ ∧ r ≤ dist (vectorFunctional ρ x) (vectorFunctional π x)
  have hY (n i) (hu : 1-p n i-p n i ∈ unitary (H →L[ℂ] H)) (ρ) (hρ : Y ρ) :
      Y (conjugateRep ρ (1-p n i-p n i) hu) := by
    let U := 1-p n i-p n i
    have hus : star U = U := by unfold U;rw [star_sub,star_sub,(hp.part n).self,star_one]
    have hui : U*U = 1 := by simpa only [hus] using (show star U*U = 1 from hu.1)
    have hc' (a : A) : Commute U (π a) :=
      ((Commute.one_left _).sub_left (hc n _ (hp.mem n i) a)).sub_left (hc n _ (hp.mem n i) a)
    have hb (b) (hb : b ∈ B) : Commute U (τ b) := by rw [← hπ _ hb];exact hc' _
    have hu' : CentralizesAt B τ x U := by
      intro T hT
      simp only [U,sub_apply,one_apply_eq_self,map_sub,inner_sub_right,hcent n i T hT]
    refine ⟨fun b h => ?_,?_⟩
    · exact (conjugate_fixed ρ hu (show Commute U (ρ b) by rw [hρ.1 _ h];exact hb b h)).trans
        (hρ.1 _ h)
    · have hπ' : conjugateRep π U hu = π := by ext a : 1;exact conjugate_fixed π hu (hc' a)
      have hv := conjugate_vector_reflection π x hu hus
      rw [hπ'] at hv
      rw [conjugate_vector_reflection ρ x hu hus,hv]
      exact hρ.2.trans (reflection_distance B τ hπ hρ.1 hu hui hb hu')

  obtain ⟨G,hG,ht⟩ := blend_limit B τ hsep (Y := Y) (fun _ h => h.1)
    ⟨σ,hσ,le_rfl⟩ hπ hm hp hc hmax hY
  have hz := blend_closure B τ (Y := Y) (z := z) (fun _ h => h.1) hG ht
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hz _
    (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  exact (not_lt.mpr hw'.2) hw

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)

set_option maxHeartbeats 750000 in
theorem constant_corner {y : H}
    (heq : ∀ σ : Rep A H, ExtendsOn B τ σ → vectorFunctional σ y = vectorFunctional τ y)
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
  have hfix : vectorFunctional τ (U y) = vectorFunctional τ y := by
    rw [← conjugate_vector_reflection τ y hu hus]
    exact heq _ (fun b hb => conjugate_fixed τ hu (hc b hb))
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


theorem varying_extensions [SeparableSpace A] [SeparableSpace H]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hf : FactorImage (B.map τ))
    (hp : ProperRestriction B τ) {y : H} (hy : ‖y‖ = 1) :
    ∃ σ : Rep A H, ExtendsOn B τ σ ∧ vectorFunctional σ y ≠ vectorFunctional τ y := by
  by_contra! h
  obtain ⟨w,hw⟩ := match_vector (τ.comp B.subtype) (τ.comp B.subtype) y y rfl
  obtain ⟨⟨U,hu⟩,q,hq⟩ := amplify_matched B τ τ hy hy hf hf (w := w) hw
  have hr := corner_retract B τ hf hy (constant_corner B τ h hq.self hq.fix hq.range) hq
  exact no_proper_via_copies B τ hsep hr τ U hu hp

theorem exclude_centralizing_diagonal [SeparableSpace A] [SeparableSpace H]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hf : FactorImage (B.map τ))
    (hp : ProperRestriction B τ) {y : H} (hy : ‖y‖ = 1) {z : Xset B τ}
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) y) z) :
    ¬ CentralizingDiagonal B τ (extRep B τ z) y := by
  intro hd
  obtain ⟨σ,hσ,hn⟩ := varying_extensions B τ hsep hf hp hy
  have he := centralizing_diagonal_unique B τ hsep hcont hd
  exact hn ((he σ hσ).trans (he τ fun _ _ => rfl).symm)

omit [IsClosed (B : Set A)] in
theorem exclude_centralizing_family (hin : FactorInputs B τ)
    {y : Copies H} (hy : ‖y‖ = 1) {z : Xset B (copiesRep τ)}
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep τ) w) y) z) :
    ¬ CentralizingFamily B (copiesRep τ) (extRep B (copiesRep τ) z) y := by
  obtain ⟨hB,hA,hsep,hH,_,hp,hf,_⟩ := hin
  let _ : SeparableSpace (Copies H) := copies_separable
  intro hd
  exact exclude_centralizing_diagonal B _ hsep (copies_factor B hf)
    (proper_copies B τ hp) hy hcont (diagonal_of_family B _ hd)

end PureSW
end