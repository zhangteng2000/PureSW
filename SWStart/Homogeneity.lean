import SWStart.StateDistance

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem iso_from_states (hD : IsClosed (D : Set (H →L[ℂ] H))) (hw : Wide D)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ T ∈ commutantAlgebra D, ‖T‖ ≤ 2 → ‖T x‖^2 - ‖T y‖^2 < 3*d^2/4) :
    ∃ U ∈ D, star U*U = 1 ∧ dist (U y) x < 2*d := by
  have hh : ∃ v, IsoCone D y v ∧ ‖x-v‖ < d := by
    by_contra! hn
    obtain ⟨T,ht,hn',hs,hx'⟩ := quantitative_join hD hw (cone_closed y) hd hn
    have he := hs y ⟨1,D.one_mem,by simp,1,zero_le_one,by simp⟩
    rw [hx] at hx'
    rw [hy] at he
    linarith only [h T ht hn',hx',he]
  obtain ⟨_,⟨U,hu,hi,c,hc,rfl⟩,he⟩ := hh
  have he' : ‖U y‖ = 1 := (iso_norm_apply hi y).trans hy
  have hn := abs_norm_sub_norm_le x (c • U y)
  rw [hx,norm_smul,he',mul_one,Real.norm_of_nonneg hc] at hn
  refine ⟨U,hu,hi,?_⟩
  apply lt_of_le_of_lt (dist_triangle _ (c • U y) _)
  rw [dist_eq_norm,dist_comm,dist_eq_norm,show U y-c • U y = (1-c) • U y by
    rw [sub_smul,one_smul],norm_smul,he',mul_one,Real.norm_eq_abs]
  linarith

theorem finish_column {s t a : H →L[ℂ] H} (h : SplitPair s t)
    (ha : star a*a = 1) (C : StarSubalgebra ℂ (H →L[ℂ] H))
    (hs : s ∈ commutantAlgebra C) (ht : t ∈ commutantAlgebra C)
    (hc : a ∈ commutantAlgebra C) :
    ∃ u ∈ unitary (H →L[ℂ] H), u ∈ commutantAlgebra C ∧ u*s = a*s := by
  let R := commutantAlgebra C
  let b := a*s
  let p := 1-b*star b
  have hb : star b*b = 1 := by unfold b;rw [star_mul,mul_assoc,← mul_assoc (star a),ha,one_mul,h.left]
  have hps : star p = p := by simp [p]
  have hpi : p*p = p := by
    unfold p
    rw [sub_mul,one_mul,mul_sub,mul_one,mul_assoc b,← mul_assoc (star b),hb,one_mul,
      sub_self,sub_zero]
  have hi : star (a*t)*(a*t) = 1 := by rw [star_mul,mul_assoc,← mul_assoc (star a),ha,one_mul,h.right]
  have hpp : p*(a*t) = a*t := by
    unfold p b
    rw [sub_mul,one_mul,mul_assoc (a*s),star_mul,mul_assoc (star s),← mul_assoc (star a),ha,
      one_mul,h.orth,mul_zero,sub_zero]
  obtain ⟨r,hr,hr',hc'⟩ := absorb_projection hi hps hpi hpp
  have hm : b ∈ R := R.mul_mem hc hs
  have hms : star b ∈ R := star_mem hm
  have hmp : p ∈ R := R.sub_mem R.one_mem (R.mul_mem hm hms)
  have hmr : r ∈ R := by
    apply commutant_iff.mpr
    intro T hT
    have hh : a*t ∈ R := R.mul_mem hc ht
    exact hc' T (commutant_iff.mp hmp T hT).symm (commutant_iff.mp hh T hT).symm
      (commutant_iff.mp hmp _ (star_mem hT)).symm (commutant_iff.mp hh _ (star_mem hT)).symm
  have hp : SplitPair b r := by
    refine ⟨hb,hr,?_,by rw [hr'];unfold p;abel⟩
    have he : p*r = r := by rw [← hr',mul_assoc,hr,mul_one]
    have hh : star b*p = 0 := by unfold p;rw [mul_sub,mul_one,← mul_assoc,hb,one_mul,sub_self]
    rw [← he,← mul_assoc,hh,zero_mul]
  refine ⟨_,matchSum_unitary (two_part hp) (two_part h),?_,
    matchSum_right (two_part h) (twoCols b r) false⟩
  apply R.sum_mem
  intro i _
  have hh : twoCols b r i ∈ R := by cases i;exact hm;exact hmr
  have ht' : twoCols s t i ∈ R := by cases i;exact hs;exact ht
  have ht'' : star (twoCols s t i) ∈ R := star_mem ht'
  exact R.mul_mem hh ht''

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem near_iso {C : StarSubalgebra ℂ (H →L[ℂ] H)} (h : Wide (commutantAlgebra C))
    {a : H →L[ℂ] H} (ha : a ∈ commutantAlgebra C) (hi : star a * a = 1)
    (y : H) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ unitary (H →L[ℂ] H), u ∈ commutantAlgebra C ∧ dist (u y) (a y) < ε := by
  obtain ⟨s,t,hp,hs,ht,hl⟩ := h
  obtain ⟨n,hn⟩ := ((hl y).eventually (ball_mem_nhds y (half_pos he))).exists
  obtain ⟨u,hu,hc,hq⟩ := finish_column (hp n) hi C (hs n) (ht n) ha
  refine ⟨u,hu,hc,?_⟩
  apply lt_of_le_of_lt (dist_triangle _ (u (s n y)) _)
  rw [dist_comm (u y),dist_eq_norm,← map_sub,unitary_preserves_norm hu,
    ← mul_apply_eq_comp,hq,mul_apply_eq_comp,dist_eq_norm,← map_sub,iso_norm_apply hi]
  rw [dist_eq_norm] at hn
  linarith only [hn]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem wide_of_shift (h : ShiftModel τ) : Wide (commutantAlgebra (B.map τ)) := by
  let R := commutantAlgebra (B.map τ)
  obtain ⟨u,w,h,ht,hu,hw⟩ := h.pair
  have eum : u ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨a,_,rfl⟩
    exact hu a
  have ewm : w ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨a,_,rfl⟩
    exact hw a
  refine ⟨fun n => widen (w^n) u,fun n => w^n*w,fun n => split_widen h (iso_power h.right n),
    ?_,fun n => R.mul_mem (R.pow_mem ewm n) ewm,widen_tendsto h ht⟩
  intro n
  have h₁ : w^n ∈ R := R.pow_mem ewm n
  have h₂ : star (w^n) ∈ R := star_mem h₁
  exact R.add_mem (R.sub_mem R.one_mem (R.mul_mem h₁ h₂)) (R.mul_mem (R.mul_mem h₁ eum) h₂)

/-- Unit vector states on the concrete bicommutant are approximately homogeneous under inner automorphisms. -/
def HomogeneousStates : Prop :=
  let P := commutantAlgebra (commutantAlgebra (B.map τ))
  ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ V ∈ unitary (H →L[ℂ] H), V ∈ P ∧
      ∀ a ∈ P, ‖⟪x,a x⟫_ℂ - ⟪V y,a (V y)⟫_ℂ‖ ≤ ε * ‖a‖

theorem products_of_states (hs : ShiftModel τ) (h : HomogeneousStates B τ) :
    DenseUnitaryProducts B τ := by
  let R := commutantAlgebra (B.map τ)
  let P := commutantAlgebra R
  intro x y hx hy ε he
  let d := ε/4
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨V,hV,hv,hl⟩ := h x y hx hy (d^2/8) (by positivity)
  have hw := wide_of_shift B τ hs
  have hh (T : H →L[ℂ] H) (ht : T ∈ P) (hn : ‖T‖ ≤ 2) :
      ‖T x‖^2 - ‖T (V y)‖^2 < 3*d^2/4 := by
    have ht' : star T ∈ P := star_mem ht
    have hb := (Complex.re_le_norm _).trans (hl _ (P.mul_mem ht' ht))
    rw [Complex.sub_re,mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair,← adj_pair,
      CStarRing.norm_star_mul_self] at hb
    change RCLike.re ⟪T x,T x⟫_ℂ - RCLike.re ⟪T (V y),T (V y)⟫_ℂ ≤ _ at hb
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hb
    have hq := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg T) hn)
      (show 0 ≤ d^2/8 by positivity)
    nlinarith only [hb,hq,sq_pos_of_pos hd]
  have hR : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  obtain ⟨a,ha,hi,hx'⟩ := iso_from_states hR hw hx ((unitary_preserves_norm hV y).trans hy) hd hh
  obtain ⟨u,hu,hc,hn⟩ := near_iso hw ha hi (V y) (half_pos he)
  refine ⟨u,hu,hc,V,hV,fun T ht => (commutant_iff.mp hv _ (commutant_iff.mpr ht)).symm,?_⟩
  rw [← mul_apply_eq_comp,(commutant_iff.mp hv u hc).eq,mul_apply_eq_comp]
  apply lt_of_le_of_lt (dist_triangle _ (a (V y)) _)
  unfold d at hx'
  linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (σ : Rep A H)

/-- Under approximate homogeneity of states, a common point of continuity in a counterexample cannot have a centralizing maximal family. -/
theorem no_centralizing_family [IsClosed (B : Set A)] (hin : FactorInputs B σ)
    (hu : HomogeneousStates B (copiesRep σ))
    {z : Xset B (copiesRep σ)} {x : Copies H} (hx : ‖x‖ = 1)
    (hc : ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep σ) w) x) z) :
    ¬ CentralizingFamily B (copiesRep σ) (extRep B (copiesRep σ) z) x := by
  let _ : SeparableSpace A := hin.2.1
  let _ : SeparableSpace H := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  have hs := copies_shift_model σ
  have hr := reach_of_products B _ (products_of_states B _ hs hu)
  exact fun h => exclude_uniform_diagonal B _ hin.2.2.1 hs
    (proper_copies B σ hin.2.2.2.2.2.1) hr hx hc (diagonal_of_family B _ h)

/-- A sufficient criterion for the case without a trace vector. Both existence hypotheses remain in the statement. -/
theorem retraction_of_homogeneity (hin : FactorInputs B σ)
    (hu : HomogeneousStates B (copiesRep σ))
    (hf : ∀ z : Xset B (copiesRep σ),
      (∀ x, ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep σ) w) x) z) →
      ∃ x, ‖x‖ = 1 ∧ CentralizingFamily B (copiesRep σ)
        (extRep B (copiesRep σ) z) x) : HasRetraction B σ := by
  let _ : IsClosed (B : Set A) := hin.1
  obtain ⟨⟨z,hz⟩,_,_⟩ := small_fiber_factors B hin (forced_small B σ hin)
  obtain ⟨x,hx,h⟩ := hf z hz
  exact (no_centralizing_family B σ hin hu hx (hz x) h).elim

end PureSW
end