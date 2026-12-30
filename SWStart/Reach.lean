import SWStart.Centralizing

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

/-- For a given target and tolerance, the norm bound on elements of B is independent of the initial unit vector.
    A unitary from the commutant may act first. -/
def UniformReach : Prop :=
  ∀ x : H, ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ y : H, ‖y‖ = 1 →
    ∃ U ∈ unitary (H →L[ℂ] H), U ∈ commutantAlgebra (B.map τ) ∧
      ∃ b ∈ B, ‖b‖ ≤ M ∧ dist (τ b (U y)) x < ε

theorem bounded_sandwich {b : A} {M : ℝ} (hb : ‖b‖ ≤ M) (f g : A →L[ℂ] ℂ) :
    dist (sandwich b f) (sandwich b g) ≤ dist f g * M^2 := by
  rw [dist_eq_norm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  have ha : ‖star b*a*b‖ ≤ M^2*‖a‖ := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
    rw [norm_star,mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (norm_nonneg b) hb) (norm_nonneg _)
  rw [mul_assoc]
  exact ((f-g).le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem move_test {π ρ : Rep A H} (hp : ExtendsOn B τ π) (hr : ExtendsOn B τ ρ)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (hc : U ∈ commutantAlgebra (B.map τ))
    {b : A} (hb : b ∈ B) {M : ℝ} (hm : ‖b‖ ≤ M) {y : H} {δ : ℝ}
    (h : ∀ π ρ : Rep A H, ExtendsOn B τ π → ExtendsOn B τ ρ →
      dist (vectorFunctional π y) (vectorFunctional ρ y) < δ) :
    dist (vectorFunctional π (τ b (U y))) (vectorFunctional ρ (τ b (U y))) ≤ δ*M^2 := by
  have hs := star_unitary_mem hu
  let move (σ : Rep A H) := conjugateRep σ (star U) hs
  have he (σ : Rep A H) (hext : ExtendsOn B τ σ) : ExtendsOn B τ (move σ) := by
    intro a ha
    have hm' : star U ∈ commutantAlgebra (B.map τ) := star_mem hc
    have hca : Commute (star U) (σ a) := by
      rw [hext a ha]
      exact commutant_iff.mp hm' _ ⟨a,ha,rfl⟩
    exact (conjugate_fixed σ hs hca).trans (hext a ha)
  have hh (σ : Rep A H) (hext : ExtendsOn B τ σ) :
      sandwich b (vectorFunctional (move σ) y) = vectorFunctional σ (τ b (U y)) := by
    have e : vectorFunctional (move σ) y = vectorFunctional σ (U y) := by
      ext a : 1
      change ⟪y,(star U*σ a*star (star U)) y⟫_ℂ = ⟪U y,σ a (U y)⟫_ℂ
      rw [star_star,mul_apply_eq_comp,mul_apply_eq_comp,adj_pair]
    rw [e,sandwich_vector,hext b hb]
  rw [← hh π hp,← hh ρ hr]
  exact (bounded_sandwich hm _ _).trans (mul_le_mul_of_nonneg_right
    (h _ _ (he π hp) (he ρ hr)).le (sq_nonneg _))

theorem reach_rigidity (hu : UniformReach B τ)
    (hn : ∀ δ : ℝ, 0 < δ → ∃ y : H, ‖y‖ = 1 ∧ ∀ π ρ : Rep A H,
      ExtendsOn B τ π → ExtendsOn B τ ρ → dist (vectorFunctional π y) (vectorFunctional ρ y) < δ)
    {π ρ : Rep A H} (hp : ExtendsOn B τ π) (hr : ExtendsOn B τ ρ) : π = ρ := by
  apply StarAlgHom.ext
  intro a
  have ht : (π a).toLinearMap = (ρ a).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪π a x,x⟫_ℂ = ⟪ρ a x,x⟫_ℂ
    have hh : ∀ ε : ℝ, 0 < ε → ∃ z : H, dist z x < ε ∧
        ‖⟪z,π a z⟫_ℂ - ⟪z,ρ a z⟫_ℂ‖ < ε := by
      intro ε hε
      obtain ⟨M,hm,h⟩ := hu x ε hε
      let δ := ε / (M^2*(‖a‖+1))
      obtain ⟨y,hy,hy'⟩ := hn δ (by unfold δ;positivity)
      obtain ⟨U,hU,hc,b,hb,hb',hz⟩ := h y hy
      refine ⟨_,hz,?_⟩
      have hs := move_test B τ hp hr hU hc hb hb' hy'
      apply lt_of_le_of_lt ((dual_dist_iff _ _ (show 0 < δ*M^2 by unfold δ;positivity)).mp hs a)
      have he : δ*(M^2*(‖a‖+1)) = ε := div_mul_cancel₀ _ (by positivity)
      have hd : 0 < δ*M^2 := by unfold δ;positivity
      linarith
    let f (z : H) := ‖⟪z,π a z⟫_ℂ - ⟪z,ρ a z⟫_ℂ‖
    have hf : Continuous f := ((continuous_id.inner (π a).continuous).sub
      (continuous_id.inner (ρ a).continuous)).norm
    have hz : f x = 0 := by
      by_contra hne
      have hpos : 0 < f x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨r,rp,he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x))
        (f x/2) (by positivity)
      obtain ⟨z,hz,hz'⟩ := hh (min r (f x/2)) (by positivity)
      have hd := he (lt_of_lt_of_le hz (min_le_left _ _))
      rw [Real.dist_eq] at hd
      have hl : f z < f x/2 := lt_of_lt_of_le hz' (min_le_right _ _)
      linarith [(abs_lt.mp hd).1]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (sub_eq_zero.mp (norm_eq_zero.mp
      (show ‖⟪x,π a x⟫_ℂ - ⟪x,ρ a x⟫_ℂ‖ = 0 from hz)))
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun ht x

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

/-- The product of the unitary groups of two mutual commutants has dense orbits on the unit sphere. -/
def DenseUnitaryProducts : Prop :=
  ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ unitary (H →L[ℂ] H), U ∈ commutantAlgebra (B.map τ) ∧
      ∃ V ∈ unitary (H →L[ℂ] H), DoubleCommutes (B.map τ) V ∧ dist (V (U y)) x < ε

theorem reach_of_products [IsClosed (B : Set A)] (hd : DenseUnitaryProducts B τ) :
    UniformReach B τ := by
  intro x ε hε
  by_cases hx : x = 0
  · refine ⟨1,one_pos,fun y _ => ⟨1,(unitary _).one_mem,(commutantAlgebra _).one_mem,
      0,B.zero_mem,by simp,?_⟩⟩
    simpa only [hx,map_zero,zero_apply,dist_self] using hε
  have hpos := norm_pos_iff.mpr hx
  refine ⟨‖x‖,hpos,?_⟩
  intro y hy
  let x' := (‖x‖ : ℂ)⁻¹ • x
  have hx' : ‖x'‖ = 1 := by
    rw [show x' = (‖x‖ : ℂ)⁻¹ • x from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hpos.ne']
  have hδ : 0 < ε/‖x‖ := by positivity
  obtain ⟨U,hu,hc,V,hv,hb,h⟩ := hd x' y hx' hy _ hδ
  have hd' : DoubleCommutes ((⊤ : StarSubalgebra ℂ B).map (τ.comp B.subtype)) V := by
    intro t ht
    apply hb
    rintro _ ⟨b,hb',rfl⟩
    exact ht _ ⟨⟨b,hb'⟩,by trivial,rfl⟩
  have hh : star V (V (U y)) = U y := by rw [← mul_apply_eq_comp,hv.1,one_apply_eq_self]
  obtain ⟨c,hc',ht⟩ := approach_unit (τ.comp B.subtype) hd' rfl hh
  obtain ⟨n,hn⟩ := (ht.eventually (isOpen_ball.mem_nhds (mem_ball.mpr h))).exists
  have hh' : dist (τ (c n) (U y)) x' < ε/‖x‖ := hn
  refine ⟨U,hu,hc,(‖x‖ : ℂ) • (c n : A),B.smul_mem (c n).property _,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact mul_le_of_le_one_right hpos.le (hc' n)
  · have he : (‖x‖ : ℂ) • x' = x := by
      unfold x'
      rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hpos.ne'),one_smul]
    have hdist := dist_smul₀ (‖x‖ : ℂ) (τ (c n) (U y)) x'
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hdist
    rw [map_smul,smul_apply,hdist]
    exact (lt_div_iff₀' hpos).mp hh'

theorem exclude_uniform_diagonal [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    (hprop : ProperRestriction B τ) (hu : UniformReach B τ)
    {z : Xset B τ} {x : H} (hx : ‖x‖ = 1)
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z) :
    ¬ CentralizingDiagonal B τ (extRep B τ z) x := by
  intro hd
  obtain ⟨ρ,hr,_,hne⟩ := changed_by_unitary B hprop
  exact hne (reach_rigidity B τ hu
    (fun _ h => narrow_vectors B τ hsep hshift hx hcont hd h) hr (fun _ _ => rfl))

theorem exclude_homogeneous [IsClosed (B : Set A)] (hin : FactorInputs B τ)
    (hu : DenseUnitaryProducts B (copiesRep τ)) :
    ∃ z : Xset B (copiesRep τ), (∀ x,
      ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep τ) w) x) z) ∧
      ∀ x, ‖x‖ = 1 → ¬ CentralizingDiagonal B (copiesRep τ)
        (extRep B (copiesRep τ) z) x := by
  let _ : SeparableSpace A := hin.2.1
  obtain ⟨⟨z,hz⟩,_,_⟩ := small_fiber_factors B hin (forced_small B τ hin)
  refine ⟨z,hz,fun x hx => ?_⟩
  exact exclude_uniform_diagonal B _ hin.2.2.1 (copies_shift_model τ)
    (proper_copies B τ hin.2.2.2.2.2.1) (reach_of_products B _ hu) hx (hz x)

end PureSW
end