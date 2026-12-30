import SWStart.Control

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (σ : Rep A H)

/-- We require the vector state to be tracial only on a corner of the bicommutant of the restricted representation. -/
def TracialCorner (x : H) : Prop :=
  ∃ p ∈ commutantAlgebra (commutantAlgebra (B.map σ)), star p = p ∧ p*p = p ∧ p x = x ∧
    ∀ a ∈ commutantAlgebra (commutantAlgebra (B.map σ)), ∀ b ∈ commutantAlgebra
      (commutantAlgebra (B.map σ)), ⟪x,a (p (b x))⟫_ℂ = ⟪x,b (p (a x))⟫_ℂ

theorem right_of_left [IsClosed (B : Set A)] {x : H} (h : TracialCorner B σ x) :
    RightTrace B σ x := by
  let R := commutantAlgebra (B.map σ)
  let P := commutantAlgebra R
  let K := orbitSpace (σ.comp B.subtype) x
  obtain ⟨p,hp,hs,hi,hx,ht⟩ := h
  have app (T : H →L[ℂ] H) (hm : T ∈ R) (ho : T x ∈ K) :
      ∃ a : ℕ → H →L[ℂ] H, (∀ i, a i ∈ P) ∧ (∀ i, ‖star (a i) x‖ = ‖a i x‖) ∧
        Tendsto (fun i => a i x) atTop (𝓝 (T x)) := by
    obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp
      (show T x ∈ closure (range (cyclicMap (σ.comp B.subtype) x)) from ho)
    have ho' (n : ℕ) : ∃ a ∈ P, a x = v n := by
      obtain ⟨b,hb⟩ := hv n
      exact ⟨σ b,commutant_iff.mpr (fun t ht =>
        (commutant_iff.mp (show t ∈ R from ht) _ ⟨b,b.property,rfl⟩).symm),hb⟩
    choose b hb he using ho'
    let a (n) := p*b n*p
    have ha (n) : a n ∈ P := P.mul_mem (P.mul_mem hp (hb n)) hp
    refine ⟨a,ha,?_,?_⟩
    · intro n
      have ha' : star (a n) ∈ P := star_mem (ha n)
      have hh := ht _ (ha n) _ ha'
      have h₁ : p*a n = a n := by unfold a;rw [← mul_assoc,← mul_assoc,hi]
      have h₂ : p*star (a n) = star (a n) := by
        unfold a;rw [star_mul,hs,← mul_assoc,hi]
      rw [← mul_apply_eq_comp p,h₂,← mul_apply_eq_comp p,h₁] at hh
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
        adj_pair (star (a n)),star_star,hh,adj_pair (a n)]
    · have hh := (p.continuous.tendsto _).comp hl
      rw [← mul_apply_eq_comp,(commutant_iff.mp hp T hm).eq,mul_apply_eq_comp,hx] at hh
      apply hh.congr'
      exact Eventually.of_forall fun n => by
        change p (v n) = (p*b n*p) x
        rw [mul_apply_eq_comp,hx,mul_apply_eq_comp,he]
  have dist' (T a : H →L[ℂ] H) (hm : T ∈ R) (ha : a ∈ P)
      (he : ‖star a x‖ = ‖a x‖) :
      ‖star a x-star T x‖^2 = ‖a x-T x‖^2 + ‖star T x‖^2 - ‖T x‖^2 := by
    have h₀ : ⟪star a x,star T x⟫_ℂ = ⟪T x,a x⟫_ℂ := by
      have hu : star T ∈ R := star_mem hm
      rw [adj_pair (star a),star_star,← mul_apply_eq_comp,(commutant_iff.mp ha _ hu).eq,
        mul_apply_eq_comp,← adj_pair]
    rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),he,h₀,inner_re_symm (T x)]
    ring
  have cmp (T : H →L[ℂ] H) (hm : T ∈ R) (ho : T x ∈ K) :
      ‖T x‖^2 ≤ ‖star T x‖^2 := by
    obtain ⟨a,ha,he,hl⟩ := app T hm ho
    have ht' := ((hl.sub (tendsto_const_nhds (x := T x))).norm.pow 2).add_const (‖star T x‖^2)
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at ht'
    apply ge_of_tendsto ht'
    refine Eventually.of_forall fun n => ?_
    exact sub_nonneg.mp ((sq_nonneg _).trans_eq (dist' T _ hm (ha n) (he n)))
  intro T hm h₁ h₂ S hS
  have hm' : star T ∈ R := star_mem hm
  have hh := cmp (star T) hm' (h₂ x)
  rw [star_star] at hh
  have hnorm := le_antisymm hh (cmp T hm (h₁ x))
  obtain ⟨a,ha,he,hl⟩ := app T hm (h₁ x)
  have hl' : Tendsto (fun n => star (a n) x) atTop (𝓝 (star T x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢
    apply hl.congr'
    refine Eventually.of_forall fun n => ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [dist' T (a n) hm (ha n) (he n),hnorm,add_sub_cancel_right]
  have eq : ⟪x,T (S x)⟫_ℂ = ⟪star T x,S x⟫_ℂ := by rw [adj_pair (star T),star_star]
  rw [eq]
  have hL := hl'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := S x))
  have hR := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) ((S.continuous.tendsto _).comp hl)
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  refine Eventually.of_forall fun n => ?_
  change ⟪star (a n) x,S x⟫_ℂ = ⟪x,S (a n x)⟫_ℂ
  rw [adj_pair,star_star,← mul_apply_eq_comp,(commutant_iff.mp (ha n) _ hS).eq,mul_apply_eq_comp]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u
variable (B : StarSubalgebra ℂ A) (σ : Rep A H)

/-- Any nonzero tracial corner contradicts proper restriction. The vector state is realized on the amplified space. -/
theorem exclude_trace_corner (hin : FactorInputs B σ)
    (x : Copies H) (hx : ‖x‖ = 1) : ¬ TracialCorner B (copiesRep σ) x := by
  let _ : IsClosed (B : Set A) := hin.1
  let _ : SeparableSpace H := hin.2.2.2.1
  exact fun h => exclude_right B σ hin (forced_small B σ hin) x hx
    (right_of_left B _ h)

/-- A counterexample must exclude tracial corners in both the bicommutant and the commutant and satisfy the estimates at every tolerance. -/
theorem obstruction_conditions [IsClosed (B : Set A)] (hin : FactorInputs B σ) :
    SmallFiber B σ ∧ AllFactors B σ ∧ AllLinked B σ ∧
    (¬ HasTraceVector B (copiesRep σ)) ∧
    (∀ x : Copies H, ‖x‖ = 1 →
      (¬ TracialCorner B (copiesRep σ) x) ∧ (¬ RightTrace B (copiesRep σ) x)) ∧
    ∃ z : Xset B (copiesRep σ),
      (∀ x, ContinuousAt (fun w => vectorFunctional (extRep B (copiesRep σ) w) x) z) ∧
      ∀ x : Copies H, ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ y : Copies H, ‖y‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : Rep A (Copies H), ExtendsOn B (copiesRep σ) ρ →
        ∀ a : A, ‖a‖ ≤ 1 → ‖extRep B (copiesRep σ) z a x‖ < δ → ‖ρ a y‖^2 < ε := by
  let _ : SeparableSpace A := hin.2.1
  let _ : SeparableSpace H := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  have hs := forced_small B σ hin
  obtain ⟨⟨z,hz⟩,hf,hl⟩ := small_fiber_factors B hin hs
  refine ⟨hs,hf,hl,small_no_trace B σ hin hs,
    fun x hx => ⟨exclude_trace_corner B σ hin x hx,exclude_right B σ hin hs x hx⟩,
    z,hz,fun x hx ε hε => ?_⟩
  exact controlled_vector B _ hin.2.2.1 (copies_shift_model σ) hx (hz x) hε

/-- A local criterion for the case without a trace vector. A tracial corner of the amplified bicommutant suffices. -/
theorem retraction_with_corner (hin : FactorInputs B σ)
    (h : ∃ x : Copies H, ‖x‖ = 1 ∧ TracialCorner B (copiesRep σ) x) : HasRetraction B σ := by
  obtain ⟨x,hx,hc⟩ := h
  exact (exclude_trace_corner B σ hin x hx hc).elim

theorem core_after_large (hr : NoTraceStep.{u}) : SeparableCase.{u} :=
  core_after_trace hr large_flat_step

theorem local_after_large (hr : NoTraceStep.{u}) : LocalStatement.{u} :=
  local_after_trace hr large_flat_step

/-- NoTraceStep is equivalent to the main theorem. The forward direction uses main_after_large, and the converse rules out proper inclusion by the separable case. -/
theorem no_trace_iff_main : NoTraceStep.{u} ↔ MainStatement.{u} := by
  refine ⟨main_after_large,?_⟩
  intro h A _ C K _ _ _ τ hin _ _ _ _ _
  have he := main_iff_core.mp h A C hin.1 hin.2.1 hin.2.2.1
  obtain ⟨a,ha⟩ := hin.2.2.2.2.2.1
  exfalso
  apply ha
  intro T ht
  exact ht _ ⟨a,by rw [he];trivial,rfl⟩

end PureSW
end
