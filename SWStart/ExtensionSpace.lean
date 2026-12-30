import SWStart.Envelope

/-! The representation space is a Gδ set in the weak operator compactification.
    Quadratic form tests detect when the limit operators still satisfy the multiplicative relations. -/
noncomputable section
open Set Filter TopologicalSpace Metric
open scoped InnerProductSpace Topology
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

def momentGap (p : Envelope B ρ) (a : A) (x y : H) : ℝ :=
  (⟪x,observe B ρ p (star a*a) x⟫_ℂ).re -
    2 * (⟪observe B ρ p a x,y⟫_ℂ).re + ‖y‖^2

def slack (p : Envelope B ρ) (a : A) (x : H) : ℝ :=
  (⟪x,observe B ρ p (star a*a) x⟫_ℂ).re - ‖observe B ρ p a x‖ ^ 2

theorem momentGap_cont (a : A) (x y : H) :
    Continuous (fun p : Envelope B ρ => momentGap B ρ p a x y) :=
  ((Complex.continuous_re.comp (observe_cont B ρ (star a*a) x x)).sub
    (continuous_const.mul (Complex.continuous_re.comp (observe_inner B ρ a x y)))).add
    continuous_const

theorem momentGap_eq (p : Envelope B ρ) (a : A) (x y : H) :
    momentGap B ρ p a x y = slack B ρ p a x + ‖observe B ρ p a x - y‖^2 := by
  unfold momentGap slack
  rw [norm_sub_sq (𝕜 := ℂ)]
  change _ = _ + (‖observe B ρ p a x‖^2 - 2 * (⟪observe B ρ p a x,y⟫_ℂ).re + ‖y‖^2)
  ring

theorem slack_of_rep {p : Envelope B ρ} (hp : p ∈ Xset B ρ) (a : A) (x : H) :
    slack B ρ p a x = 0 := by
  obtain ⟨π,_,he⟩ := hp
  unfold slack observe
  rw [he,he,vector_square]
  exact sub_eq_zero.mpr (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem slack_nonneg (p : Envelope B ρ) (a : A) (x : H) : 0 ≤ slack B ρ p a x := by
  let y := observe B ρ p a x
  have h : 0 ≤ momentGap B ρ p a x y := by
    apply closure_minimal (s := Xset B ρ) _
      (isClosed_le (continuous_const (y := (0:ℝ))) (momentGap_cont B ρ a x y)) (dense_Xset B ρ p)
    intro q hq
    change 0 ≤ momentGap B ρ q a x y
    rw [momentGap_eq,slack_of_rep B ρ hq,zero_add]
    exact sq_nonneg _
  simpa only [momentGap_eq,y,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using h

theorem strong_at_zero_slack (p : Envelope B ρ) (a : A) (x : H)
    (hz : slack B ρ p a x = 0) :
    ContinuousAt (fun q => observe B ρ q a x) p := by
  let y := observe B ρ p a x
  have he : momentGap B ρ p a x y = 0 := by
    rw [momentGap_eq,hz,show observe B ρ p a x - y = 0 from sub_self _,norm_zero]
    norm_num
  have h := (momentGap_cont B ρ a x y).tendsto p
  rw [he] at h
  have ht : Tendsto (fun q => ‖observe B ρ q a x - y‖^2) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ h
    intro q
    rw [momentGap_eq]
    exact le_add_of_nonneg_left (slack_nonneg B ρ q a x)
  have ht' := (Real.continuous_sqrt.tendsto _).comp ht
  rw [Real.sqrt_zero] at ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact ht'.congr' (Eventually.of_forall fun _ => Real.sqrt_sq (norm_nonneg _))

theorem observe_mul (p : Envelope B ρ) (hz : ∀ a x, slack B ρ p a x = 0)
    (a b : A) : observe B ρ p (a*b) = observe B ρ p a * observe B ρ p b := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let l := 𝓝[Xset B ρ] p
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_Xset B ρ p)
  have h1 := ((observe_cont B ρ (a*b) x y).tendsto p).mono_left
    (show l ≤ 𝓝 p from nhdsWithin_le_nhds)
  have h2 := ((strong_at_zero_slack B ρ p (star a) y (hz _ _)).inner
    (strong_at_zero_slack B ρ p b x (hz _ _)) (𝕜 := ℂ)).tendsto.mono_left
      (show l ≤ 𝓝 p from nhdsWithin_le_nhds)
  rw [mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left (observe B ρ p a),
    ← ContinuousLinearMap.star_eq_adjoint,← observe_star]
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards [show Xset B ρ ∈ l from self_mem_nhdsWithin] with q hq
  obtain ⟨π,_,he⟩ := hq
  simp only [observe,he,map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,mul_apply_eq_comp]

theorem mem_Xset_iff (p : Envelope B ρ) :
    p ∈ Xset B ρ ↔ ∀ a x, slack B ρ p a x = 0 := by
  refine ⟨fun h => slack_of_rep B ρ h,fun hz => ?_⟩
  let π : Rep A H :=
    { toFun := observe B ρ p
      map_zero' := by rw [observe_restrict B ρ p 0 B.zero_mem,map_zero]
      map_one' := by rw [observe_restrict B ρ p 1 B.one_mem,map_one]
      map_add' := observe_add B ρ p
      map_mul' := observe_mul B ρ p hz
      commutes' := by
        intro r
        rw [observe_restrict B ρ p _ (B.algebraMap_mem r)]
        exact ρ.commutes r
      map_star' := observe_star B ρ p }
  exact ⟨π,observe_restrict B ρ p,fun _ => rfl⟩

theorem slack_continuous (p : Envelope B ρ) :
    Continuous (fun ax : A × H => slack B ρ p ax.1 ax.2) := by
  have hc : Continuous (observe B ρ p) := (observeLinear B ρ p).continuous
  have hs : Continuous (fun ax : A × H => observe B ρ p (star ax.1 * ax.1) ax.2) :=
    (hc.comp (continuous_fst.star.mul continuous_fst)).clm_apply continuous_snd
  have ht : Continuous (fun ax : A × H => observe B ρ p ax.1 ax.2) :=
    (hc.comp continuous_fst).clm_apply continuous_snd
  exact (Complex.continuous_re.comp (continuous_snd.inner hs)).sub (ht.norm.pow 2)

theorem Xset_Gdelta [SeparableSpace A] [SeparableSpace H] : IsGδ (Xset B ρ) := by
  let d := denseSeq (A × H)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let U (i n : ℕ) := ⋃ y : H,
    {p : Envelope B ρ | momentGap B ρ p (d i).1 (d i).2 y < r n}
  have ho (i n) : IsOpen (U i n) := isOpen_iUnion fun y =>
    isOpen_lt (momentGap_cont B ρ (d i).1 (d i).2 y) continuous_const
  have he : Xset B ρ = ⋂ i, ⋂ n, U i n := by
    ext p
    constructor
    · intro hp
      refine mem_iInter.mpr fun i => mem_iInter.mpr fun n => ?_
      apply mem_iUnion.mpr
      refine ⟨observe B ρ p (d i).1 (d i).2,?_⟩
      change momentGap B ρ p _ _ _ < _
      rw [momentGap_eq,slack_of_rep B ρ hp,sub_self,norm_zero]
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero]
      unfold r
      positivity
    · intro hp
      apply (mem_Xset_iff B ρ p).mpr
      intro a x
      apply (denseRange_denseSeq (A × H)).induction_on (p :=
        fun ax => slack B ρ p ax.1 ax.2 = 0) (a,x) (isClosed_eq (slack_continuous B ρ p)
          continuous_const)
      intro i
      apply le_antisymm _ (slack_nonneg B ρ p _ _)
      by_contra! h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt h
      have hU := mem_iInter.mp (mem_iInter.mp hp i) n
      obtain ⟨y,hy⟩ := mem_iUnion.mp hU
      change momentGap B ρ p (d i).1 (d i).2 y < r n at hy
      rw [momentGap_eq] at hy
      exact not_lt_of_ge hn.le (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hy)
  rw [he]
  exact IsGδ.iInter fun i => IsGδ.iInter_of_isOpen (ho i)

theorem Xset_baire [SeparableSpace A] [SeparableSpace H] : BaireSpace (Xset B ρ) := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  exact (Xset_Gdelta B ρ).baireSpace_of_t2Space_locallyCompactSpace

def extRep (z : Xset B ρ) : Rep A H :=
  (show z.val.val ∈ realization B ρ from z.property).choose

theorem extRep_fix (z : Xset B ρ) (b : A) (hb : b ∈ B) : extRep B ρ z b = ρ b :=
  (show z.val.val ∈ realization B ρ from z.property).choose_spec.1 b hb

theorem extRep_eq (z : Xset B ρ) (a : A) : extRep B ρ z a = observe B ρ z.val a :=
  ((show z.val.val ∈ realization B ρ from z.property).choose_spec.2 a).symm

theorem extRep_cont (a : A) (v : H) :
    Continuous (fun z : Xset B ρ => extRep B ρ z a v) := by
  simp_rw [extRep_eq]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (strong_at_zero_slack B ρ z.val a v (slack_of_rep B ρ z.property a v)).comp
    continuous_subtype_val.continuousAt

theorem extRep_surjective (π : Rep A H) (he : ExtendsOn B ρ π) :
    ∃ z : Xset B ρ, extRep B ρ z = π := by
  obtain ⟨p,hp,hh⟩ := realize_rep B ρ π he
  let z : Xset B ρ := ⟨⟨p,subset_closure hp⟩,hp⟩
  refine ⟨z,DFunLike.ext _ _ fun a => ?_⟩
  exact (extRep_eq B ρ z a).trans (hh a)

theorem Xset_nonempty : Nonempty (Xset B ρ) := by
  obtain ⟨z,_⟩ := extRep_surjective B ρ ρ (fun _ _ => rfl)
  exact ⟨z⟩

end PureSW
end