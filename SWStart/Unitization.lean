import SWStart.Reduction
import SWStart.UnitExtension

/-! External unitization for Theorem 1.2. The algebra A need not have an identity. -/
noncomputable section
open TopologicalSpace Set Filter
open scoped ComplexOrder Topology
namespace PureSW
universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A

def unitized (B : NonUnitalStarSubalgebra ℂ A) : StarSubalgebra ℂ U where
  carrier := {x | x.snd ∈ B}
  add_mem' := fun hx hy => B.add_mem hx hy
  mul_mem' := by
    intro x y hx hy
    change (x * y).snd ∈ B
    rw [Unitization.snd_mul]
    exact B.add_mem (B.add_mem (B.toNonUnitalSubalgebra.toSubmodule.smul_mem _ hy) (B.toNonUnitalSubalgebra.toSubmodule.smul_mem _ hx)) (B.mul_mem hx hy)
  algebraMap_mem' := fun _ => B.zero_mem
  star_mem' := by
    intro a ha
    change star a.snd ∈ B
    exact star_mem (show a.snd ∈ B from ha)

theorem unitized_closed (B : NonUnitalStarSubalgebra ℂ A) (hb : IsClosed (B : Set A)) :
    IsClosed (unitized B : Set U) :=
  hb.preimage (show Continuous (fun x : U => x.snd) from Unitization.continuous_snd)

theorem unitized_eq_top (B : NonUnitalStarSubalgebra ℂ A) (h : unitized B = ⊤) :
    B = ⊤ := by
  apply top_unique
  intro x _
  exact StarSubalgebra.eq_top_iff.mp h (x : U)

theorem unitized_separable (B : NonUnitalStarSubalgebra ℂ A) (hb : SeparableSpace B) :
    SeparableSpace (unitized B) := by
  let _ : SeparableSpace B := hb
  let f : ℂ × B → U := fun p => algebraMap ℂ U p.1 + ((p.2 : A) : U)
  have hf : Continuous f :=
    ((continuous_algebraMap ℂ U).comp continuous_fst).add
      (Unitization.continuous_inr.comp (continuous_subtype_val.comp continuous_snd))
  have hi : (unitized B : Set U) ⊆ Set.range f := by
    intro x hx
    exact ⟨(x.fst, ⟨x.snd, hx⟩), Unitization.inl_fst_add_inr_snd_eq x⟩
  exact ((isSeparable_range hf).mono hi).separableSpace

theorem unitized_quotient_separable (B : NonUnitalStarSubalgebra ℂ A)
    (hq : SeparableSpace (A ⧸ B.toNonUnitalSubalgebra.toSubmodule)) :
    SeparableSpace (Q (unitized B)) := by
  let V := B.toNonUnitalSubalgebra.toSubmodule
  let W := subspace (unitized B)
  let _ : SeparableSpace (A ⧸ V) := hq
  let j : A →ₗ[ℂ] U :=
    { toFun := fun a => (a : U)
      map_add' := by intros; exact Unitization.inr_add ℂ _ _
      map_smul' := by intros; exact Unitization.inr_smul ℂ _ _ }
  let f := V.mapQ W j (by intro x hx; exact hx)
  have hf : Continuous f := V.isQuotientMap_mkQ.continuous_iff.mpr
    (W.continuous_mkQ.comp (show Continuous (fun x : A => (x : U)) from Unitization.continuous_inr))
  have hsur : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W z
    refine ⟨V.mkQ x.snd, (Submodule.Quotient.eq W).mpr ?_⟩
    change ((x.snd : U) - x).snd ∈ B
    have hz : ((x.snd : U) - x).snd = 0 := by
      change x.snd - x.snd = 0
      exact sub_self _
    rw [hz]
    exact B.zero_mem
  exact isSeparable_univ_iff.mp (hsur.range_eq ▸ isSeparable_range hf)

def onIdeal (Φ : U →L[ℂ] ℂ) : A →L[ℂ] ℂ where
  toFun := fun a => Φ (a : U)
  map_add' := by intro a b; simp only [Unitization.inr_add, map_add]
  map_smul' := by intro z a; simp only [Unitization.inr_smul, map_smul, RingHom.id_apply]
  cont := Φ.continuous.comp Unitization.continuous_inr

theorem from_ideal_and_one {Φ Ψ : U →L[ℂ] ℂ}
    (ho : Φ 1 = Ψ 1) (he : onIdeal Φ = onIdeal Ψ) : Φ = Ψ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← Unitization.inl_fst_add_inr_snd_eq x, map_add, map_add]
  have hi : Φ (x.snd : U) = Ψ (x.snd : U) := DFunLike.congr_fun he x.snd
  have hsc : (Unitization.inl x.fst : U) = x.fst • (1 : U) := by
    exact Algebra.algebraMap_eq_smul_one x.fst
  rw [hi, hsc, map_smul, map_smul, ho]

theorem onIdeal_liftFunctional (φ : A →L[ℂ] ℂ) : onIdeal (liftFunctional φ) = φ :=
  ContinuousLinearMap.ext (liftFunctional_inr φ)

theorem onIdeal_contracting {Φ : U →L[ℂ] ℂ} (h : Φ ∈ states U) : ‖onIdeal Φ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖Φ (x : U)‖ ≤ _
  simpa only [h.1, Unitization.norm_inr] using Φ.le_opNorm (x : U)

theorem onIdeal_positive {Φ : U →L[ℂ] ℂ} (h : Φ ∈ states U) (x : A) :
    0 ≤ onIdeal Φ (star x * x) := by
  change 0 ≤ Φ ((star x * x : A) : U)
  rw [Unitization.inr_mul, Unitization.inr_star]
  exact h.2 _

private theorem unit_segment {Φ Ψ Θ : U →L[ℂ] ℂ} (hΦ : Φ ∈ states U)
    (hΨ : Ψ ∈ states U) (hΘ : Θ ∈ states U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h : a • onIdeal Ψ + b • onIdeal Θ = onIdeal Φ) : Φ ∈ openSegment ℝ Ψ Θ := by
  refine ⟨a, b, ha, hb, hab, from_ideal_and_one ?_ h⟩
  change a • Ψ 1 + b • Θ 1 = Φ 1
  rw [state_apply_one hΨ, state_apply_one hΘ, state_apply_one hΦ, ← add_smul, hab, one_smul]

theorem onIdeal_norm_one_of_ne_zero {Φ : U →L[ℂ] ℂ} (h : Φ ∈ pureStates U)
    (hn : onIdeal Φ ≠ 0) : ‖onIdeal Φ‖ = 1 := by
  refine le_antisymm (onIdeal_contracting h.1) (le_of_not_gt ?_)
  intro hl
  let r := ‖onIdeal Φ‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  let φ := r⁻¹ • onIdeal Φ
  have hs : φ ∈ states A := by
    constructor
    · change ‖r⁻¹ • onIdeal Φ‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    · intro x
      exact smul_nonneg (inv_nonneg.mpr hr.le) (onIdeal_positive h.1 x)
  have hseg : Φ ∈ openSegment ℝ (liftFunctional φ) (liftFunctional (0 : A →L[ℂ] ℂ)) := by
    refine unit_segment h.1 (lift_state hs) lift_zero_state hr
      (sub_pos.mpr hl) (by rw [add_comm, sub_add_cancel]) ?_
    rw [onIdeal_liftFunctional, onIdeal_liftFunctional]
    apply ContinuousLinearMap.ext
    intro x
    change r • (r⁻¹ • onIdeal Φ x) + (1 - ‖onIdeal Φ‖) • (0 : ℂ) = onIdeal Φ x
    rw [smul_zero, add_zero, smul_inv_smul₀ hr.ne']
  have hzero := ((mem_extremePoints.mp h).2 _ (lift_state hs) _ lift_zero_state hseg).2
  exact hn ((congrArg onIdeal hzero.symm).trans (onIdeal_liftFunctional 0))

theorem onIdeal_pure_or_zero {Φ : U →L[ℂ] ℂ} (h : Φ ∈ pureStates U) :
    onIdeal Φ ∈ insert 0 (pureStates A) := by
  by_cases hn : onIdeal Φ = 0
  · exact Or.inl hn
  refine Or.inr ⟨⟨onIdeal_norm_one_of_ne_zero h hn, onIdeal_positive h.1⟩, ?_⟩
  intro ψ hψ θ hθ hs
  obtain ⟨a, b, ha, hb, hab, he⟩ := hs
  have hseg := unit_segment h.1 (lift_state hψ) (lift_state hθ) ha hb hab
    (by rw [onIdeal_liftFunctional, onIdeal_liftFunctional]; exact he)
  have heq := h.2 (lift_state hψ) (lift_state hθ) hseg
  exact (onIdeal_liftFunctional ψ).symm.trans (congrArg onIdeal heq)

theorem unitized_separates (B : NonUnitalStarSubalgebra ℂ A)
    (h : SeparatesOn (B : Set A) (insert 0 (pureStates A))) :
    SeparatesOn (unitized B : Set U) (pureStates U) := by
  intro Φ Ψ hΦ hΨ he
  refine from_ideal_and_one ((state_apply_one hΦ.1).trans (state_apply_one hΨ.1).symm) ?_
  exact h (onIdeal_pure_or_zero hΦ) (onIdeal_pure_or_zero hΨ) (fun x hx => he (x : U) hx)

/-- The last paragraph of Theorem 1.2 reduces the general case to the common identity case. -/
theorem main_of_unital (hu : UnitalCase.{u}) : MainStatement.{u} := by
  intro E _ B hB hsep hs
  apply unitized_eq_top B
  apply hu _ _ (unitized_closed B hB) (unitized_separates B hsep)
  exact hs.imp (unitized_separable B) (unitized_quotient_separable B)

/-- Deduce Theorem 1.2 from the separable case core and the reflection of separation href. -/
theorem main_of_core_and_reflection (core : SeparableCase.{u})
    (href : ∀ (E : Type u) [CStarAlgebra E] (B : StarSubalgebra ℂ E),
      IsClosed (B : Set E) → SeparatesOn (B : Set E) (pureStates E) →
        SeparableSpace (Q B) → ReflectsSeparation B) : MainStatement.{u} :=
  main_of_unital (unital_of_core_and_reflection core href)

/-- The separable B case requires no reflection hypothesis on the quotient. -/
theorem main_of_separable_B (core : SeparableCase.{u})
    (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hsep : SeparatesOn (B : Set A) (insert 0 (pureStates A)))
    (hs : SeparableSpace B) : B = ⊤ :=
  unitized_eq_top B (eq_top_of_separable_B core _ (unitized_closed B hB)
    (unitized_separable B hs) (unitized_separates B hsep))

end PureSW
end
