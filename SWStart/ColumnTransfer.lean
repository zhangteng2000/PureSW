import SWStart.ReflectionClosure

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem defect_intertwiner {π ρ : Rep A H} {T : H →L[ℂ] H}
    (hi : ∀ a, ρ a*T = T*π a) (hn : ‖T‖ ≤ 1) :
    ∃ S : H →L[ℂ] H, star T*T + star S*S = 1 ∧ ∀ a, Commute S (π a) := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have h : star T*T ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans hn
  let S := CFC.sqrt (1-star T*T)
  have hs : star S = S := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  refine ⟨S,?_,fun a => ?_⟩
  · rw [hs,show S*S = 1-star T*T from CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h),add_sub_cancel]
  · have hc : Commute (star T*T) (π a) := by
      change star T*T*π a = π a*(star T*T)
      rw [mul_assoc,← hi,← mul_assoc,intertwine_star hi,mul_assoc]
    exact ((Commute.one_left _).sub_left hc).cfcₙ_nnreal NNReal.sqrt

theorem approx_column {C : StarSubalgebra ℂ (H →L[ℂ] H)} (h : Wide (commutantAlgebra C))
    {V : H →L[ℂ] H} (hi : star V*V = 1) (hv : V ∈ commutantAlgebra C) :
    ∃ u : ℕ → H →L[ℂ] H, (∀ n, u n ∈ unitary (H →L[ℂ] H)) ∧
      (∀ n, u n ∈ commutantAlgebra C) ∧ ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (V x)) := by
  obtain ⟨s,t,hp,hs,ht,hl⟩ := h
  choose u hu hc hq using fun n => finish_column (hp n) hi C (hs n) (ht n) hv
  refine ⟨u,hu,hc,fun x => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hm := (tendsto_const_nhds (x := x)).sub (hl x)
  have hr := hm.norm.add hm.norm
  rw [sub_self,norm_zero,zero_add] at hr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hr
  intro n
  rw [← dist_eq_norm]
  refine (dist_triangle _ (u n (s n x)) _).trans ?_
  rw [dist_eq_norm,← map_sub,unitary_preserves_norm (hu n),← mul_apply_eq_comp,hq,
    mul_apply_eq_comp,dist_eq_norm,← map_sub,iso_norm_apply hi,norm_sub_rev (s n x)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)
theorem extRep_tendsto_filter {ι : Type*} {l : Filter ι} {z : ι → Xset B ρ} {w : Xset B ρ}
    (hs : ∀ a x, Tendsto (fun n => extRep B ρ (z n) a x) l (𝓝 (extRep B ρ w a x))) :
    Tendsto z l (𝓝 w) := by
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
  change Tendsto (fun n => ((z n).val.val a).val p) l (𝓝 ((w.val.val a).val p))
  simp_rw [he]
  exact ((hs a p.1).inner (tendsto_const_nhds (x := p.2)) (𝕜 := ℂ)).const_mul _



theorem unitary_test_limit {ι : Type*} {l : Filter ι} (π : Rep A H)
    (W : ι → Rep A H) (u : ι → H →L[ℂ] H)
    (hu : ∀ i, u i ∈ unitary (H →L[ℂ] H)) {V : H →L[ℂ] H}
    (hl : ∀ x, Tendsto (fun i => u i x) l (𝓝 (V x)))
    (ht : ∀ a x, Tendsto (fun i => W i a (V x)) l (𝓝 (V (π a x))))
    (a : A) (x : H) :
    Tendsto (fun i => conjugateRep (W i) (star (u i)) (star_unitary_mem (hu i)) a x)
      l (𝓝 (π a x)) := by
  have hd : Tendsto (fun i => W i a (u i x)) l (𝓝 (V (π a x))) := by
    apply (ht a x).congr_dist
    have hh := (tendsto_iff_dist_tendsto_zero.mp (hl x)).const_mul ‖a‖
    rw [mul_zero] at hh
    apply squeeze_zero (fun _ => dist_nonneg) _ hh
    intro i
    rw [dist_comm,dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((W i a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hd.dist (hl (π a x))
  rw [dist_self] at h
  apply h.congr'
  apply Eventually.of_forall
  intro i
  change dist (W i a (u i x)) (u i (π a x)) =
    dist ((star (u i)*W i a*star (star (u i))) x) (π a x)
  have hn := unitary_preserves_norm (hu i) ((star (u i)*W i a*u i) x - π a x)
  rw [map_sub,← mul_apply_eq_comp,← mul_assoc,← mul_assoc,(hu i).2,one_mul,mul_apply_eq_comp] at hn
  rw [star_star,dist_eq_norm,dist_eq_norm,hn]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

set_option maxHeartbeats 450000 in
theorem transfer_column (hs : ShiftModel τ) {z : Xset B τ} {x : H}
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    {V : H →L[ℂ] H} (hi : star V*V = 1) (hv : V ∈ commutantAlgebra (B.map τ))
    {ι : Type*} {l : Filter ι} (W : ι → Rep A H) (he : ∀ i, ExtendsOn B τ (W i))
    (ht : ∀ a y, Tendsto (fun i => W i a (V y)) l (𝓝 (V (extRep B τ z a y)))) :
    Tendsto (fun i => vectorFunctional (W i) (V x)) l (𝓝 (vectorFunctional (extRep B τ z) x)) := by
  obtain ⟨u,hu,hc,hl⟩ := approx_column (wide_of_shift B τ hs) hi hv
  let f := (atTop : Filter ℕ) ×ˢ l
  let G (p : ℕ × ι) := conjugateRep (W p.2) (star (u p.1)) (star_unitary_mem (hu p.1))
  have hg (p) : ExtendsOn B τ (G p) := by
    intro b hb
    have hm : star (u p.1) ∈ commutantAlgebra (B.map τ) := star_mem (hc _)
    have hcomm : Commute (star (u p.1)) (W p.2 b) := by
      rw [he _ _ hb]
      exact commutant_iff.mp hm _ ⟨b,hb,rfl⟩
    exact (conjugate_fixed _ _ hcomm).trans (he _ b hb)
  choose w hw using fun p => extRep_surjective B τ _ (hg p)
  have hw' : Tendsto w f (𝓝 z) := by
    apply extRep_tendsto_filter
    intro a y
    simp_rw [hw]
    exact unitary_test_limit (ι := ℕ × ι) (l := f) (extRep B τ z) (fun p => W p.2) (fun p => u p.1)
      (fun p : ℕ × ι => hu p.1) (V := V) (fun t => (hl t).comp tendsto_fst)
      (fun b t => (ht b t).comp tendsto_snd) a y
  have ht' : Tendsto (fun p : ℕ × ι => vectorFunctional (W p.2) (u p.1 x)) f
      (𝓝 (vectorFunctional (extRep B τ z) x)) := by
    apply (hcont.tendsto.comp hw').congr'
    apply Eventually.of_forall
    intro p
    simp only [Function.comp_apply,hw]
    ext a : 1
    change ⟪x,(star (u p.1)*W p.2 a*star (star (u p.1))) x⟫_ℂ =
      ⟪u p.1 x,W p.2 a (u p.1 x)⟫_ℂ
    rw [star_star,mul_apply_eq_comp,mul_apply_eq_comp,adj_pair (u p.1)]
  rw [← map_snd_prod (atTop : Filter ℕ) l,tendsto_map'_iff]
  apply ht'.congr_dist
  have h := (hl x).comp (tendsto_fst (g := l))
  have h' := (h.norm.add_const ‖V x‖).mul (h.sub (tendsto_const_nhds (x := V x))).norm
  rw [sub_self,norm_zero,mul_zero] at h'
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h'
  rw [dist_eq_norm]
  exact vector_perturbation (W p.2) (NonUnitalStarAlgHom.norm_apply_le _) (u p.1 x) (V x)
    _ _ (fun _ => rfl) (fun _ => rfl)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {s t T S : H →L[ℂ] H}

theorem pair_column (h : SplitPair s t) (hh : star T*T + star S*S = 1) :
    star (s*T + t*S) * (s*T + t*S) = 1 := by
  simp only [star_add,star_mul,add_mul,mul_add,← mul_assoc]
  rw [mul_assoc (star T) (star s) s,h.left,mul_one,mul_assoc (star T) (star s) t,h.orth,
    mul_zero,zero_mul,zero_add,mul_assoc (star S) (star t) s,split_rev h,mul_zero,zero_mul,
    add_zero,mul_assoc (star S) (star t) t,h.right,mul_one,hh]

theorem pair_evaluation {π ρ W : Rep A H} (h : SplitPair s t)
    (hu : ∀ a, W a * s = s * ρ a) (hv : ∀ a, W a * t = t * π a) (x y : H) :
    vectorFunctional W (s x + t y) = vectorFunctional ρ x + vectorFunctional π y := by
  ext a : 1
  change ⟪s x+t y,W a (s x+t y)⟫_ℂ = ⟪x,ρ a x⟫_ℂ + ⟪y,π a y⟫_ℂ
  rw [map_add,← mul_apply_eq_comp,hu,← mul_apply_eq_comp (W a) t,hv,
    mul_apply_eq_comp,mul_apply_eq_comp,inner_add_left,adj_pair,adj_pair,map_add,map_add,
    ← mul_apply_eq_comp (star s) s,← mul_apply_eq_comp (star s) t,
    ← mul_apply_eq_comp (star t) s,← mul_apply_eq_comp (star t) t,h.left,h.right,h.orth,
    split_rev h,zero_apply,zero_apply,one_apply_eq_self,one_apply_eq_self,add_zero,zero_add]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

set_option maxHeartbeats 550000 in
theorem transfer_contraction (hs : ShiftModel τ) {z w : Xset B τ} {x : H}
    (hcont : ContinuousAt (fun r => vectorFunctional (extRep B τ r) x) z)
    {T : H →L[ℂ] H} (hi : ∀ a, extRep B τ w a * T = T * extRep B τ z a)
    (hn : ‖T‖ ≤ 1) :
    ContinuousAt (fun r => vectorFunctional (extRep B τ r) (T x)) w := by
  let π := extRep B τ z
  let ρ := extRep B τ w
  let R := commutantAlgebra (B.map τ)
  obtain ⟨S,hS,hSc⟩ := defect_intertwiner hi hn
  obtain ⟨s,t,hp,hs',ht,_⟩ := wide_of_shift B τ hs
  have hw (r : Xset B τ) := combine_rep (E := ∅) (hp 0)
    (blocks_iff.mpr ⟨hs' 0,by simp⟩) (blocks_iff.mpr ⟨ht 0,by simp⟩)
    (show ExtendsOn B τ (extRep B τ r) from extRep_fix B τ r)
    (show ExtendsOn B τ π from extRep_fix B τ z) (by simp) (by simp)
  choose W hW _ hu hv using hw
  let V := s 0*T + t 0*S
  have hvR : V ∈ R := by
    have hm : T ∈ R := by
      apply commutant_iff.mpr
      rintro _ ⟨b,hb,rfl⟩
      have h := hi b
      rw [extRep_fix _ _ _ _ hb,extRep_fix _ _ _ _ hb] at h
      exact h.symm
    have hm' : S ∈ R := by
      apply commutant_iff.mpr
      rintro _ ⟨b,hb,rfl⟩
      change Commute S (τ b)
      rw [← extRep_fix B τ z b hb]
      exact hSc _
    exact R.add_mem (R.mul_mem (hs' 0) hm) (R.mul_mem (ht 0) hm')
  have hact (r : Xset B τ) (a : A) (y : H) :
      W r a (V y) = s 0 (extRep B τ r a (T y)) + t 0 (π a (S y)) := by
    simp only [V,add_apply,mul_apply_eq_comp,map_add]
    rw [← mul_apply_eq_comp,hu,← mul_apply_eq_comp _ (t 0),hv,mul_apply_eq_comp,mul_apply_eq_comp]
  have hh (a) (y) : Tendsto (fun r => W r a (V y)) (𝓝 w) (𝓝 (V (π a y))) := by
    simp_rw [hact]
    have e : V (π a y) = s 0 (ρ a (T y)) + t 0 (π a (S y)) := by
      change (s 0*T+t 0*S) (π a y) = _
      rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,← mul_apply_eq_comp T (π a),
        ← hi,← mul_apply_eq_comp S (π a),(hSc a).eq,mul_apply_eq_comp,mul_apply_eq_comp]
    rw [e]
    exact (((s 0).continuous.tendsto _).comp ((extRep_cont B τ a (T y)).tendsto w)).add_const _
  have h := transfer_column B τ hs hcont (V := V) (pair_column (hp 0) hS) hvR W hW hh
  have he (r) : vectorFunctional (W r) (V x) =
      vectorFunctional (extRep B τ r) (T x) + vectorFunctional π (S x) := by
    exact pair_evaluation (hp 0) (hu r) (hv r) (T x) (S x)
  simp_rw [he] at h
  have hh' := h.sub_const (vectorFunctional π (S x))
  simp only [add_sub_cancel_right] at hh'
  have eq := tendsto_nhds_unique (show Tendsto (fun r => vectorFunctional (extRep B τ r) (T x))
    (pure w) (𝓝 (vectorFunctional ρ (T x))) from by rw [Tendsto,map_pure]; exact pure_le_nhds _)
    (hh'.mono_left (pure_le_nhds _))
  rw [← eq] at hh'
  exact hh'

end PureSW
end