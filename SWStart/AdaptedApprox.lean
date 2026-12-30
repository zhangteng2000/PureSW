import SWStart.GraphSplit

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

omit [CompleteSpace H] in
theorem gain_scale (c : ℝ) (x y : H) : gain (c • x) (c • y) = c^2*gain x y := by
  rw [gain_bound,← smul_sub,norm_real_sq,norm_real_sq,gain_bound,mul_sub]

theorem graph_limit (hD : IsClosed (D : Set (H →L[ℂ] H))) (hw : Wide D)
    (h : JoinClosed D G) (x b : H) {m : ℝ} (hx : ∀ y, G y → gain x y ≤ m)
    (he : dot x b = m)
    (hs : ∀ v : H, ∀ r : ℝ, (∀ y, G y → gain v y ≤ r) → 2 * dot v b - m ≤ r)
    {T : H →L[ℂ] H} (ht : T ∈ D) {v : H} (hv : G v) :
    gain (T x) v ≤ dot (T x) (T b) := by
  have hm (r : ℝ) : r • T ∈ D := by
    rw [← Complex.coe_smul]
    exact D.toSubalgebra.toSubmodule.smul_mem _ ht
  choose c hc hn hi hg using fun r => gain_graph hD hw h x hx (hm r)
  have hi' (r : ℝ) : 1-c r = (r^2) • (c r*(star T*T)) := by
    rw [hi,star_smul,star_trivial,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
      smul_smul,sq,mul_assoc]
  have hlim : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh : Tendsto (fun r : ℝ => r^2 * ‖star T*T‖) (𝓝[>] 0) (𝓝 0) := by
      have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (ht'.pow 2).mul_const ‖star T*T‖
    apply squeeze_zero (fun _ => norm_nonneg _) _ hh
    intro r
    rw [norm_sub_rev,hi',norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hn r))) (sq_nonneg _)
  have hdot (y : H) : Continuous (fun w : H => dot w y) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hv' (r : ℝ) (hr : 0 < r) :
      gain (T (c r x)) v ≤ dot (c r ((star T*T) x)) b := by
    let u := c r x+c r x-x
    let w := (r • T) (c r x)+(r • T) (c r x)
    have hl : 2 * dot u b - m ≤ m - gain w ((2*r) • v) :=
      hs _ _ (fun y hy => le_sub_iff_add_le.mpr (hg r _ _ hy (h.scale hv (2*r))))
    have hw' : w = (2*r) • T (c r x) := by
      change r • T (c r x)+r • T (c r x) = _
      rw [← add_smul,two_mul]
    have hu : u = x - (2*r^2) • c r ((star T*T) x) := by
      have hh := DFunLike.congr_fun (hi' r) x
      change x - c r x = (r^2) • c r ((star T*T) x) at hh
      rw [two_mul,add_smul,← hh]
      unfold u;abel
    have hh : dot u b = m - (2*r^2)*dot (c r ((star T*T) x)) b := by
      rw [hu,← he,← dot_scale]
      simp only [dot,inner_sub_left,map_sub]
    rw [hh,hw',gain_scale] at hl
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith only [hl]
  have hap (y : H) : Tendsto (fun r => c r y) (𝓝[>] 0) (𝓝 y) := by
    have hh : Continuous (fun L : H →L[ℂ] H => L y) := by fun_prop
    exact (hh.tendsto _).comp hlim
  have hl₁ : Tendsto (fun r => gain (T (c r x)) v) (𝓝[>] 0) (𝓝 (gain (T x) v)) :=
    (gain_cont v).continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp
      (hap _))
  have hl₂ : Tendsto (fun r => dot (c r ((star T*T) x)) b) (𝓝[>] 0)
      (𝓝 (dot ((star T*T) x) b)) := (hdot b).continuousAt.tendsto.comp
        (hap _)
  have hh := le_of_tendsto_of_tendsto hl₁ hl₂ (eventually_mem_nhdsWithin.mono hv')
  rwa [dot,mul_apply_eq_comp,adj_pair,star_star] at hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

theorem orbit_domination (σ : Rep A H) (x y : H)
    (hb : ∃ C : ℝ, ∀ a, ‖σ a y‖ ≤ C * ‖σ a x‖)
    (hg : ∀ b, G b → ∀ a, gain (σ a y) b ≤ ‖σ a x‖^2) :
    ∃ w : H →L[ℂ] H, w x = y ∧ (∀ a, Commute w (σ a)) ∧
      ∀ b, G b → ‖star w b‖^2 ≤ ‖b‖^2 := by
  let M := orbitSpace σ x
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let d : A →ₗ[ℂ] M := (cyclicMap σ x).codRestrict M (orbit_mem σ x)
  have hd : DenseRange d := by
    intro z
    rw [closure_subtype]
    apply closure_mono _ z.property
    rintro _ ⟨a,rfl⟩
    exact ⟨d a,⟨a,rfl⟩,rfl⟩
  let f := cyclicMap σ y

  have he : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖d a‖ := hb
  let R := f.extendOfNorm d
  have hR (a : A) : R (d a) = σ a y := LinearMap.extendOfNorm_eq hd he a
  let p : H →L[ℂ] M := M.starProjection.codRestrict M (fun z => M.starProjection_apply_mem z)
  let w := R.comp p

  have h2 (z : H) : w.adjoint z ∈ M := by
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
  have h3 (a : A) : w (σ a x) = σ a y := by
    have hp : p (σ a x) = d a :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (orbit_mem σ x a))
    change R (p _) = _
    rw [hp,hR]

  have hi (a : A) (z) (hz : z ∈ M) : σ a z ∈ M := by
    apply orbit_ind σ x (P := fun t => σ a t ∈ M)
      ((Submodule.isClosed_topologicalClosure _).preimage (σ a).continuous) _ hz
    intro b
    rw [← mul_apply_eq_comp,← map_mul]
    exact orbit_mem _ _ _
  have h4 (a : A) (z) : star w (σ a z) = σ a (star w z) := by
    apply sub_eq_zero.mp
    apply orbit_eq σ x (M.sub_mem (h2 _) (hi _ _ (h2 _)))
    intro b
    have hh (u v : H) : ⟪u,σ a v⟫_ℂ = ⟪σ (star a) u,v⟫_ℂ := by
      rw [map_star,adj_pair,star_star]
    rw [← ContinuousLinearMap.star_eq_adjoint,inner_sub_right,← adj_pair,hh,hh (σ b x),← adj_pair,
      ← mul_apply_eq_comp (σ (star a)) (σ b),← map_mul,h3,h3,map_mul,mul_apply_eq_comp,sub_self]
  refine ⟨w,by simpa only [map_one,one_apply_eq_self] using h3 1,?_,?_⟩
  · intro a
    have h : star w * σ (star a) = σ (star a)*star w :=
      ContinuousLinearMap.ext (h4 (star a))
    have hh := congrArg star h
    rw [star_mul,star_mul,star_star,← map_star,star_star] at hh
    exact hh.symm
  · intro b h
    have hh : gain (w (star w b)) b ≤ ‖star w b‖^2 := by
      apply orbit_ind σ x (P := fun t => gain (w t) b ≤ ‖t‖^2)
        (isClosed_le ((gain_cont b).comp w.continuous) (continuous_id.norm.pow 2)) _ (h2 b)
      intro a
      rw [h3]
      exact hg b h a
    rw [gain,dot,adj_pair,inner_self_eq_norm_sq] at hh
    linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

omit [CompleteSpace H] in
theorem half_add_norm (x b : H) :
    ‖(1/2:ℝ) • (x+b)‖^2 = (‖x‖^2 + ‖b‖^2 + 2*dot x b)/4 := by
  rw [norm_real_sq,norm_add_sq (𝕜 := ℂ),dot]
  ring

/-- A quadratic form from a self-adjoint element of the commutant separates vector sets closed under block direct sums and scaling. -/
theorem separate_join (hD : IsClosed (D : Set (H →L[ℂ] H))) (hw : Wide D)
    (h : JoinClosed D G) {x : H} (hx : x ∉ closure {y | G y}) :
    ∃ Y ∈ commutantAlgebra D, star Y = Y ∧ (∀ y, G y → qv Y y ≤ 0) ∧ 0 < qv Y x := by
  let _ : IsClosed (D : Set (H →L[ℂ] H)) := hD
  obtain ⟨b,m,hb,hm,hd,hg,hs⟩ := support_vector h x hx
  let y := (1/2:ℝ) • (x+b)
  have hy : ‖y‖^2 < ‖x‖^2 := by unfold y;rw [half_add_norm,hd];linarith
  let σ : Rep D H := D.subtype
  have hg' (a : D) (z) (hz : G z) : gain (σ a x) z ≤ dot (σ a x) (σ a b) :=
    graph_limit hD hw h x b hg hd hs a.property hz
  have he (a : D) : ‖σ a y‖^2 = (‖σ a x‖^2 + ‖σ a b‖^2 + 2*dot (σ a x) (σ a b))/4 := by
    unfold y
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul,map_add,half_add_norm]
  have hc : ∃ C : ℝ, ∀ a, ‖σ a x‖ ≤ C*‖σ a y‖ := by
    refine ⟨2,fun a => ?_⟩
    have h₀ := hg' a 0 h.zero
    rw [gain,dot,inner_zero_right,map_zero,norm_zero] at h₀
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖σ a y‖)).mp
    rw [mul_pow,he]
    linarith only [h₀,sq_nonneg ‖σ a b‖]
  have hg₁ (z) (hz : G z) (a : D) : gain (σ a x) z ≤ ‖σ a y‖^2 := by
    apply (hg' a z hz).trans
    rw [he]
    have hh := sq_nonneg ‖σ a x-σ a b‖
    rw [norm_sub_sq (𝕜 := ℂ)] at hh
    unfold dot
    linarith only [hh]
  obtain ⟨w,he',hw',hg₂⟩ := orbit_domination σ y x hc hg₁
  let Y := w*star w-1
  have hw₁ : w ∈ commutantAlgebra D := commutant_iff.mpr fun t ht => hw' ⟨t,ht⟩
  have hw₂ : star w ∈ commutantAlgebra D := star_mem hw₁
  have hY (v : H) : qv Y v = ‖star w v‖^2-‖v‖^2 := by
    rw [show Y = w*star w-1 from rfl,qv_sub,qv_one,← qv_one (star w v),← qv_pull,star_star,mul_one]
  refine ⟨Y,(commutantAlgebra D).sub_mem ((commutantAlgebra D).mul_mem hw₁ hw₂)
    (commutantAlgebra D).one_mem,by unfold Y; rw [star_sub,star_one,star_mul,star_star],?_,?_⟩
  · intro v hv
    rw [hY]
    exact sub_nonpos.mpr (hg₂ v hv)
  · rw [hY]
    have hh := sq_nonneg ‖y-star w x‖
    rw [norm_sub_sq (𝕜 := ℂ),← adj_pair,he',inner_self_eq_norm_sq] at hh
    linarith only [hh,hy]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {B : StarSubalgebra ℂ A} {τ : Rep A H} {m : ℕ} {v : Fin m → H →L[ℂ] H}
    {Z : H →L[ℂ] H}

theorem adapted_closure (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hz : BothSigns (commutantAlgebra (B.map τ)) Z) (hf : FactorImage (B.map τ))
    (hm : ShiftModel τ) {x : H} (hx : x ∈ balancedVec Z) :
    x ∈ closure {y | Adapted B τ (cuts v) Z y} := by
  let D := blocks B τ (cuts v)
  have hD : IsClosed (D : Set (H →L[ℂ] H)) :=
    (Set.isClosed_centralizer _).inter (Set.isClosed_centralizer _)
  have hw := wide_blocks hv hr hm
  have hg : JoinClosed D (Adapted B τ (cuts v) Z) := by
    constructor
    · obtain ⟨π,he,hc,_⟩ := fixed_blocks hv hr
      exact ⟨π,he,hc,∅,fun _ h => (notMem_empty _ h).elim,fun _ _ _ => by simp [evalSign]⟩
    · intro b hb r
      rw [← Complex.coe_smul]
      exact adapted_smul hb _
    · intro s t h hs ht a b ha hb
      exact adapted_join ha hb hz.mem h hs ht
  by_contra h
  obtain ⟨Y,hy,hs,hd,he⟩ := separate_join hD hw hg h
  exact he.not_ge (adapted_bound hv hr hz hf hw hy hs hd hx)

theorem adapted_approx (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hz : BothSigns (commutantAlgebra (B.map τ)) Z) (hf : FactorImage (B.map τ))
    (hm : ShiftModel τ) {x : H} (hx : x ∈ balancedVec Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Rep A H, ExtendsOn B τ π ∧ (∀ p ∈ cuts v, ∀ a, Commute p (π a)) ∧
      ∃ F, ReducingFamily π F ∧ ∀ T ∈ commutantAlgebra (B.map τ), ‖T‖ ≤ 1 →
        (∀ q ∈ F, Commute T q) → ‖evalSign Z x T‖ < ε := by
  let V := {y : H | ‖x-y‖*‖x‖ + ‖y‖*‖x-y‖ < ε}
  have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hv' : x ∈ V := by simpa [V] using hε
  obtain ⟨y,hy,π,he,hc,F,hF,h⟩ :=
    _root_.mem_closure_iff.mp (adapted_closure hv hr hz hf hm hx) V ho hv'
  refine ⟨π,he,hc,F,hF,?_⟩
  intro T ht hn hh
  have hb (u w : H) : ‖⟪Z u,T w⟫_ℂ‖ ≤ ‖u‖*‖w‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [iso_norm_apply hz.iso]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _)
  have ha : evalSign Z x T = ⟪Z (x-y),T x⟫_ℂ + ⟪Z y,T (x-y)⟫_ℂ := by
    rw [map_sub,map_sub,inner_sub_left,inner_sub_right,
      show ⟪Z y,T y⟫_ℂ = 0 from h T ht hh,sub_zero,sub_add_cancel]
    rfl
  rw [ha]
  exact ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))).trans_lt hy

end PureSW
end