import SWStart.Reach

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

/-- It suffices to check the centralizer condition for the vector state on a maximal commuting family of reducing projections. -/
def CentralizingFamily (π : Rep A H) (x : H) : Prop :=
  ∃ F : Set (H →L[ℂ] H), ReducingFamily π F ∧
    (∀ p, star p = p → p*p = p → (∀ a, Commute p (π a)) →
      (∀ q ∈ F, Commute p q) → p ∈ F) ∧ ∀ p ∈ F, CentralizesAt B τ x p

theorem diagonal_of_family [SeparableSpace H] {π : Rep A H} {x : H}
    (h : CentralizingFamily B τ π x) : CentralizingDiagonal B τ π x := by
  obtain ⟨F,hF,hm,hx⟩ := h
  have hne : F.Nonempty :=
    ⟨1,hm _ (star_one _) (one_mul _) (fun _ => Commute.one_left _) (fun _ _ => Commute.one_left _)⟩
  obtain ⟨q,hq,hc⟩ := countable_projections hne (fun p hp => (hF p hp).1)
  let S := range π ∪ F
  have hi (n : ℕ) : q n ∈ S := Or.inr (hq n)
  have hr (n : ℕ) : star (q n) = q n ∧ q n*q n = q n ∧ ∀ a ∈ S, Commute (q n) a := by
    obtain ⟨hs,he,hπ,hf⟩ := hF _ (hq n)
    refine ⟨hs,he,?_⟩
    rintro _ (⟨a,rfl⟩|hf')
    · exact hπ a
    · exact hf _ hf'
  obtain ⟨D,m,P,hp,hmono,he,hd,hred⟩ := levels_containing q hi hr
  refine ⟨D,hmono,fun n d h a => hred n d h _ (Or.inl (mem_range_self a)),?_,
    m,P,hp,?_⟩
  swap
  · intro n i
    have hs := hred n _ (hp.mem n i)
    exact hx _ (hm _ ((hp.part n).self i) ((hp.part n).square i)
      (fun a => hs _ (Or.inl (mem_range_self a))) (fun _ h => hs _ (Or.inr h)))
  intro T Z ht hT hZ
  have hc' (X : H →L[ℂ] H) (hx : ∀ n, ∀ d ∈ D n, Commute X d) :
      ∀ p ∈ F, Commute X p := hc X (fun n => hx _ _ (he n))
  apply Commute.symm
  apply commute_of_projections S
  · rintro _ (⟨a,rfl⟩|h)
    · exact Or.inl ⟨star a,map_star π a⟩
    · rw [(hF _ h).1]
      exact Or.inr h
  · intro p hs he h
    exact hc' Z hZ p (hm _ hs he (fun a => h _ (Or.inl (mem_range_self a)))
      (fun _ hn => h _ (Or.inr hn)))
  · rintro _ (⟨a,rfl⟩|h)
    · exact ht a
    · exact hc' T hT _ h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

/-- The distance from the target to the vector set controls the separation, with an operator norm bound independent of the target. -/
theorem quantitative_join (hD : IsClosed (D : Set (H →L[ℂ] H))) (hw : Wide D)
    (h : JoinClosed D G) {x : H} {d : ℝ} (hd₀ : 0 < d)
    (hfar : ∀ z, G z → d ≤ ‖x-z‖) :
    ∃ U ∈ commutantAlgebra D, ‖U‖ ≤ 2 ∧
      (∀ z, G z → ‖U z‖^2 ≤ ‖z‖^2) ∧ ‖x‖^2 + 3*d^2/4 ≤ ‖U x‖^2 := by
  have hx : x ∉ closure {y | G y} := by
    intro hh
    obtain ⟨z,hz,hl⟩ := Metric.mem_closure_iff.mp hh d hd₀
    exact hl.not_ge (by rw [dist_eq_norm];exact hfar z hz)
  let _ : IsClosed (D : Set (H →L[ℂ] H)) := hD
  obtain ⟨b,m,hb,hm,hd,hg,hs⟩ := support_vector h x hx
  let y := (1/2:ℝ) • (x+b)
  have ht := hs x (‖x‖^2-d^2) (fun z hz => by
    rw [gain_bound]
    exact sub_le_sub_left (pow_le_pow_left₀ hd₀.le (hfar z hz) 2) _)
  have hy : ‖y‖^2 ≤ ‖x‖^2-3*d^2/4 := by
    unfold y
    rw [half_add_norm,hd]
    linarith only [ht,hd,hb]
  let σ : Rep D H := D.subtype
  have hg' (a : D) (z) (hz : G z) : gain (σ a x) z ≤ dot (σ a x) (σ a b) :=
    graph_limit hD hw h x b hg hd hs a.property hz
  have he (a : D) : ‖σ a y‖^2 = (‖σ a x‖^2 + ‖σ a b‖^2 + 2*dot (σ a x) (σ a b))/4 := by
    unfold y
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul,map_add,half_add_norm]
  have hc (a : D) : ‖σ a x‖ ≤ 2*‖σ a y‖ := by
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
  obtain ⟨w,he',hw',hg₂⟩ := orbit_domination σ y x ⟨2,hc⟩ hg₁
  obtain ⟨p,hp,hp',hl,hr,hi⟩ := match_vector σ σ y y rfl
  have hpn (v : H) : ‖star p v‖ ≤ ‖v‖ := by
    have hq : p (star p v) = star p v :=
      orbit_ind σ y (P := fun t => p t = t) (isClosed_eq p.continuous continuous_id)
        hl (hp' v)
    have h : ‖star p v‖^2 = ‖⟪star p v,v⟫_ℂ‖ := by
      calc
        _ = ‖⟪star p v,star p v⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
        _ = _ := by rw [← adj_pair p,hq]
    have hb' := h.trans_le (norm_inner_le_norm _ _)
    nlinarith [norm_nonneg v]
  have hc' (v : H) (hv : v ∈ orbitSpace σ y) : ‖w v‖ ≤ 2*‖v‖ := by
    apply orbit_ind σ y (P := fun t => ‖w t‖ ≤ 2*‖t‖)
      (isClosed_le w.continuous.norm (continuous_const.mul continuous_id.norm)) _ hv
    intro a
    rw [← mul_apply_eq_comp,(hw' a).eq,mul_apply_eq_comp,he']
    exact hc a
  let U := star p * star w
  have hU : U ∈ commutantAlgebra D := by
    have hm : w*p ∈ commutantAlgebra D :=
      commutant_iff.mpr fun T ht => (hw' ⟨T,ht⟩).mul_left (ContinuousLinearMap.ext (hi ⟨T,ht⟩))
    simpa only [star_mul] using (show star (w*p) ∈ commutantAlgebra D from star_mem hm)
  have hn (v : H) : ‖U v‖ ≤ 2*‖v‖ := by
    have h : ‖U v‖^2 = ‖⟪w (U v),v⟫_ℂ‖ := by
      have hq : p (U v) = U v :=
        orbit_ind σ y (P := fun t => p t = t) (isClosed_eq p.continuous continuous_id)
          hl (hp' (star w v))
      calc
        _ = ‖⟪U v,U v⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
        _ = _ := by
          rw [adj_pair w]
          exact congrArg norm (show ⟪U v,star p (star w v)⟫_ℂ = _ by rw [← adj_pair p,hq])
    have hs := h.trans_le ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hc' (U v) (hp' (star w v))) (norm_nonneg v)))
    nlinarith [norm_nonneg v]
  refine ⟨U,hU,ContinuousLinearMap.opNorm_le_bound U (by norm_num) hn,?_,?_⟩
  · intro v hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (hpn (star w v)) 2).trans (hg₂ v hv)
  · have hu : star U y = x := by
      have h : p y = y := by simpa only [map_one,one_apply_eq_self] using hl 1
      unfold U
      rw [star_mul,star_star,star_star,mul_apply_eq_comp,h,he']
    have hh := sq_nonneg ‖y-U x‖
    rw [norm_sub_sq (𝕜 := ℂ),← star_star U,← adj_pair,hu,inner_self_eq_norm_sq,star_star] at hh
    linarith only [hh,hy]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)}

def IsoCone (D : StarSubalgebra ℂ (H →L[ℂ] H)) (y z : H) : Prop :=
  ∃ U ∈ D, star U*U = 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ z = c • U y

theorem cone_closed (y : H) : JoinClosed D (IsoCone D y) := by
  constructor
  · exact ⟨1,D.one_mem,by simp,0,le_rfl,by simp⟩
  · rintro _ ⟨U,hu,hi,c,hc,rfl⟩ a
    rcases le_total 0 a with ha|ha
    · exact ⟨U,hu,hi,a*c,mul_nonneg ha hc,smul_smul _ _ _⟩
    · refine ⟨-U,D.neg_mem hu,by rw [star_neg,neg_mul_neg,hi],-a*c,
        mul_nonneg (neg_nonneg.mpr ha) hc,?_⟩
      rw [neg_apply,smul_neg,neg_mul,neg_smul,neg_neg,smul_smul]
  · rintro s t h hs ht _ _ ⟨U,hu,hi,c,hc,rfl⟩ ⟨V,hv,hj,d,hd,rfl⟩
    let W := c • (s*U)+d • (t*V)
    have he : W y = s (c • U y)+t (d • V y) := by
      simp only [W,add_apply,smul_apply,mul_apply_eq_comp,
        ← Complex.coe_smul,map_smul]
    have hD : W ∈ D := by
      unfold W
      rw [← Complex.coe_smul,← Complex.coe_smul]
      exact D.add_mem (D.smul_mem (D.mul_mem hs hu) _) (D.smul_mem (D.mul_mem ht hv) _)
    have hh : star t*s = 0 := by
      have h' := congrArg star h.orth
      rwa [star_mul,star_star,star_zero] at h'
    have hw : star W*W = (c^2+d^2) • (1 : H →L[ℂ] H) := by
      have e₁ : star (s*U)*(s*U) = 1 := by rw [star_mul,mul_assoc,← mul_assoc (star s),h.left,one_mul,hi]
      have e₂ : star (t*V)*(t*V) = 1 := by rw [star_mul,mul_assoc,← mul_assoc (star t),h.right,one_mul,hj]
      have e₃ : star (s*U)*(t*V) = 0 := by rw [star_mul,mul_assoc,← mul_assoc (star s),h.orth,zero_mul,mul_zero]
      have e₄ : star (t*V)*(s*U) = 0 := by rw [star_mul,mul_assoc,← mul_assoc (star t),hh,zero_mul,mul_zero]
      simp only [W,star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
        e₁,e₂,e₃,e₄,smul_zero,add_zero,zero_add,smul_smul,sq,add_smul]
    by_cases hz : c^2+d^2 = 0
    · have h₀ : c = 0 := by nlinarith
      have h₁ : d = 0 := by nlinarith
      exact ⟨1,D.one_mem,by simp,0,le_rfl,by simp [h₀,h₁]⟩
    let r := Real.sqrt (c^2+d^2)
    have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne (by positivity) (Ne.symm hz))
    have hr' : r^2 = c^2+d^2 := Real.sq_sqrt (by positivity)
    refine ⟨r⁻¹ • W,?_,?_,r,hr.le,?_⟩
    · rw [← Complex.coe_smul];exact D.smul_mem hD _
    · rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,hw,smul_smul,← sq,inv_pow,
        smul_smul,hr',inv_mul_cancel₀ hz,one_smul]
    · rw [smul_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,he]

end PureSW
end