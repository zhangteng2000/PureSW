import SWStart.PureRestriction

/-! The state space argument for diagonal uniqueness. A family of quadratic form errors tests purity of a state. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ComplexOrder
namespace PureSW
variable {A : Type*} [CStarAlgebra A]

def probe (a c : A) (z : ℂ) : A :=
  star (1 - star c) * (1 - star c) + star (c * (a-z • (1:A))) * (c * (a-z • (1:A)))

theorem probe_bounds {f : A →L[ℂ] ℂ} (hf : f ∈ states A) (a c : A) (z : ℂ) :
    0 ≤ (f (probe a c z)).re ∧
    ‖f (star (1-star c)*(1-star c))‖ ≤ (f (probe a c z)).re ∧
    ‖f (star (c*(a-z • (1:A)))*(c*(a-z • (1:A))))‖ ≤ (f (probe a c z)).re := by
  have he (x : A) : (f (star x*x)).re = ‖f (star x*x)‖ :=
    congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hf.2 x))
  rw [probe,map_add,Complex.add_re,he,he]
  exact ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),
    le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩

theorem probe_limit {f : A →L[ℂ] ℂ} (hf : f ∈ states A) (a : A)
    (c : ℕ → A) (z : ℕ → ℂ)
    (he : Tendsto (fun n => (f (probe a (c n) (z n))).re) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 (f a)) := by
  have hl := squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (probe_bounds hf a (c n) (z n)).2.1) he
  have hr := squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (probe_bounds hf a (c n) (z n)).2.2) he
  have hm (b : A) : Tendsto (fun n => f (c n*b)) atTop (𝓝 (f b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := hl.sqrt.mul_const ‖b‖
    rw [Real.sqrt_zero,zero_mul] at h
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro n
    have hk := (state_cs hf (1-star (c n)) b).1
    have hh : f (star (1-star (c n)) * b) = f b - f (c n*b) := by
      rw [star_sub,star_one,star_star,sub_mul,one_mul,map_sub]
    rw [hh,norm_sub_rev] at hk
    exact hk
  have hc : Tendsto (fun n => f (c n)) atTop (𝓝 1) := by
    simpa only [mul_one,state_apply_one hf] using hm 1
  have hd : Tendsto (fun n => f (c n*a) - z n * f (c n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have h := hr.sqrt
    rw [Real.sqrt_zero] at h
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro n
    have hk := Real.le_sqrt_of_sq_le (eval_square_le hf (c n*(a-z n • (1:A))))
    apply le_trans _ (hk.trans (Real.sqrt_le_sqrt (Complex.re_le_norm _)))
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul]
  have hn := ((hm a).sub hd).div hc one_ne_zero
  rw [sub_zero,div_one] at hn
  apply hn.congr'
  filter_upwards [hc.eventually_ne one_ne_zero] with n hn'
  change (f (c n*a) - (f (c n*a) - z n*f (c n))) / f (c n) = z n
  rw [sub_sub_cancel,mul_div_cancel_right₀ _ hn']

theorem pure_from_probes [SeparableSpace A] {f : A →L[ℂ] ℂ} (hf : f ∈ states A)
    (h : ∀ i k : ℕ, ∃ (c : A) (z : ℂ),
      (f (probe (denseSeq A i) c z)).re ≤ 1 / ((k:ℝ)+1)) : f ∈ pureStates A := by
  refine ⟨hf,?_⟩
  rintro g hg t ht ⟨r,s,hr,hs,_,he⟩
  apply ContinuousLinearMap.ext
  intro a
  apply (denseRange_denseSeq A).induction_on a (p := fun a => g a = f a)
    (isClosed_eq g.continuous f.continuous)
  intro i
  choose c z hz using h i
  have h0 := squeeze_zero (fun n => (probe_bounds hf (denseSeq A i) (c n) (z n)).1)
    hz tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhds_unique (probe_limit hg (denseSeq A i) c z ?_)
    (probe_limit hf (denseSeq A i) c z h0)
  have h1 := h0.div_const r
  rw [zero_div] at h1
  apply squeeze_zero (fun n => (probe_bounds hg (denseSeq A i) (c n) (z n)).1) _ h1
  intro n
  apply (le_div_iff₀ hr).mpr
  rw [← he,add_apply,smul_apply,smul_apply,Complex.add_re,Complex.smul_re,Complex.smul_re,mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg hs.le (probe_bounds ht _ _ _).1)

end PureSW
end