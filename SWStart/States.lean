import SWStart.Basic
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Convex.KreinMilman

/-! Sections 2 and 5. Values of states at the identity, compact faces of extensions and pure extensions. -/
noncomputable section
open scoped ComplexOrder
open Set TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

theorem pureState_ne_zero {E : Type u} [NonUnitalCStarAlgebra E] {φ : E →L[ℂ] ℂ}
    (h : φ ∈ pureStates E) : φ ≠ 0 := by
  intro h0
  have hn : ‖φ‖ = 1 := h.1.1
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

theorem state_apply_one {φ : A →L[ℂ] ℂ} (h : φ ∈ states A) : φ 1 = 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone φ := by
    apply (monotone_iff_map_nonneg φ).2
    intro a ha
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact h.2 b
  rw [← ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hm, h.1, Complex.ofReal_one]

theorem state_of_contracting_unital {φ : A →L[ℂ] ℂ} (hle : ‖φ‖ ≤ 1) (hu : φ 1 = 1) :
    φ ∈ states A := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h10 : (1 : A) ≠ 0 := by
    intro he
    rw [he, map_zero] at hu
    exact zero_ne_one hu
  let _ : Nontrivial A := ⟨1, 0, h10⟩
  have hn : ‖φ‖ = 1 := le_antisymm hle (by
    simpa only [hu, norm_one, mul_one] using φ.le_opNorm 1)
  have hm : Monotone φ := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
    (by rw [hn, Complex.ofReal_one, hu])
  exact ⟨hn, fun x => (monotone_iff_map_nonneg φ).mp hm _ (star_mul_self_nonneg x)⟩

theorem separates_insert_zero_iff (B : StarSubalgebra ℂ A) :
    SeparatesOn (B : Set A) (insert 0 (pureStates A)) ↔
    SeparatesOn (B : Set A) (pureStates A) := by
  constructor
  · intro h φ ψ hφ hψ
    exact h (mem_insert_of_mem _ hφ) (mem_insert_of_mem _ hψ)
  · intro h φ ψ hφ hψ heq
    have h1 := heq 1 B.one_mem
    rcases hφ with rfl | hφ <;> rcases hψ with rfl | hψ
    · rfl
    · exact (zero_ne_one (h1.trans (state_apply_one hψ.1))).elim
    · exact (zero_ne_one (h1.symm.trans (state_apply_one hφ.1))).elim
    · exact h hφ hψ heq

variable (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]

def restrictState (Φ : A →L[ℂ] ℂ) : C →L[ℂ] ℂ :=
  Φ.comp C.toSubalgebra.toSubmodule.subtypeL

@[simp] theorem restrict_apply (Φ : A →L[ℂ] ℂ) (x : C) :
    restrictState C Φ x = Φ (x : A) := rfl

theorem restrict_mem_states {Φ : A →L[ℂ] ℂ} (h : Φ ∈ states A) :
    restrictState C Φ ∈ states C := by
  refine state_of_contracting_unital (φ := restrictState C Φ) ?_ (state_apply_one (φ := Φ) h)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [restrict_apply]
  change ‖Φ (x : A)‖ ≤ 1 * ‖(x : A)‖
  simpa only [h.1] using Φ.le_opNorm (x : A)

/-- Hahn–Banach gives an extension of a state. -/
theorem state_extension {φ : C →L[ℂ] ℂ} (h : φ ∈ states C) :
    ∃ Φ ∈ states A, ∀ x : C, Φ x = φ x := by
  obtain ⟨Φ, he, hn⟩ := exists_extension_norm_eq C.toSubalgebra.toSubmodule φ
  refine ⟨Φ, state_of_contracting_unital (hn.trans h.1).le ?_, he⟩
  exact (he (1 : C)).trans (state_apply_one h)

/-- View the set of extensions inside the space of maps A → ℂ with pointwise convergence. -/
def extensionSet (φ : C →L[ℂ] ℂ) : Set (A → ℂ) :=
  {f | ∃ Φ ∈ states A, (∀ x : C, Φ x = φ x) ∧ (fun x => Φ x) = f}

theorem extensionSet_nonempty {φ : C →L[ℂ] ℂ} (h : φ ∈ states C) :
    (extensionSet C φ).Nonempty := by
  obtain ⟨Φ, hΦ, he⟩ := state_extension C h
  exact ⟨_, Φ, hΦ, he, rfl⟩

theorem extensionSet_compact {φ : C →L[ℂ] ℂ} (h : φ ∈ states C) :
    IsCompact (extensionSet C φ) := by
  let K : Set (WeakDual ℂ A) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1
  let F : Set (WeakDual ℂ A) := {g | ∀ x : C, g (x : A) = φ x}
  let ev : WeakDual ℂ A → A → ℂ := fun g x => g x
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  have hF : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (WeakDual.eval_continuous (x : A)) continuous_const
  have he : extensionSet C φ = ev '' (K ∩ F) := by
    ext f
    constructor
    · rintro ⟨Φ, hΦ, he, rfl⟩
      refine ⟨StrongDual.toWeakDual Φ, ⟨?_, he⟩, rfl⟩
      change Φ ∈ Metric.closedBall (0 : StrongDual ℂ A) 1
      simpa only [Metric.mem_closedBall, dist_zero_right] using hΦ.1.le
    · rintro ⟨g, ⟨hg, hg'⟩, rfl⟩
      have hn : ‖g.toStrongDual‖ ≤ 1 := by
        change g.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ A) 1 at hg
        simpa only [Metric.mem_closedBall, dist_zero_right] using hg
      exact ⟨g.toStrongDual, state_of_contracting_unital hn
        ((hg' (1 : C)).trans (state_apply_one h)), hg', rfl⟩
  rw [he]
  exact (hK.inter_right hF).image (show Continuous ev from WeakDual.coeFn_continuous)

theorem extensionSet_extreme {φ : C →L[ℂ] ℂ} (hφ : φ ∈ pureStates C)
    {f : A → ℂ} (hf : f ∈ Set.extremePoints ℝ (extensionSet C φ)) :
    ∃ Φ ∈ pureStates A, (∀ x : C, Φ x = φ x) ∧ (fun x => Φ x) = f := by
  obtain ⟨Φ, hΦ, he, rfl⟩ := hf.1
  refine ⟨Φ, ⟨hΦ, ?_⟩, he, rfl⟩
  intro Ψ hΨ Θ hΘ hs
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hs
  have hseg : φ ∈ openSegment ℝ (restrictState C Ψ) (restrictState C Θ) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    exact (DFunLike.congr_fun heq (x : A)).trans (he x)
  have hp := (mem_extremePoints.mp hφ).2 _ (restrict_mem_states C hΨ)
    _ (restrict_mem_states C hΘ) hseg
  have hΨ' : (fun x => Ψ x) ∈ extensionSet C φ :=
    ⟨Ψ, hΨ, fun x => DFunLike.congr_fun hp.1 x, rfl⟩
  have hΘ' : (fun x => Θ x) ∈ extensionSet C φ :=
    ⟨Θ, hΘ, fun x => DFunLike.congr_fun hp.2 x, rfl⟩
  have hf' := hf.2 hΨ' hΘ' ⟨a, b, ha, hb, hab, funext (DFunLike.congr_fun heq)⟩
  exact ContinuousLinearMap.ext fun x => congrFun hf' x

theorem pure_extension : PureExtension C := by
  intro φ hφ
  obtain ⟨f, hf⟩ := (extensionSet_compact C hφ.1).extremePoints_nonempty
    (extensionSet_nonempty C hφ.1)
  obtain ⟨Φ, hΦ, he, _⟩ := extensionSet_extreme C hφ hf
  exact ⟨Φ, hΦ, he⟩

theorem extensionSet_convex {φ : C →L[ℂ] ℂ} (h : φ ∈ states C) :
    Convex ℝ (extensionSet C φ) := by
  rintro _ ⟨Φ, hΦ, hΦe, rfl⟩ _ ⟨Ψ, hΨ, hΨe, rfl⟩ a b ha hb hab
  let g := a • Φ + b • Ψ
  have he (x : C) : g (x : A) = φ x := by
    change a • Φ (x : A) + b • Ψ (x : A) = φ x
    rw [hΦe x, hΨe x, ← add_smul, hab, one_smul]
  have hbnd : ‖g‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      hΦ.1, hΨ.1, mul_one, mul_one, hab]
  exact ⟨g, state_of_contracting_unital hbnd ((he 1).trans (state_apply_one h)), he, rfl⟩

/-- Equation eq:unique-pure-extension requires only a common identity and separation of pure states. -/
theorem unique_extension (hsep : SeparatesOn (C : Set A) (pureStates A))
    {φ : C →L[ℂ] ℂ} (hφ : φ ∈ pureStates C)
    {Φ Ψ : A →L[ℂ] ℂ} (hΦ : Φ ∈ states A) (hΨ : Ψ ∈ states A)
    (he : ∀ x : C, Φ x = φ x) (he' : ∀ x : C, Ψ x = φ x) : Φ = Ψ := by
  obtain ⟨Γ, hΓ, heΓ⟩ := pure_extension C φ hφ
  let singleton : Set (A → ℂ) := {fun x => Γ x}
  have hi : Set.extremePoints ℝ (extensionSet C φ) ⊆ singleton := by
    intro f hf
    obtain ⟨Δ, hΔ, heΔ, rfl⟩ := extensionSet_extreme C hφ hf
    have heq := hsep hΔ hΓ (fun x hx => (heΔ ⟨x, hx⟩).trans (heΓ ⟨x, hx⟩).symm)
    rw [heq]
    exact mem_singleton _
  have hsub : extensionSet C φ ⊆ singleton := by
    rw [← closure_convexHull_extremePoints (extensionSet_compact C hφ.1)
      (extensionSet_convex C hφ.1)]
    exact closure_minimal (convexHull_min hi (convex_singleton _)) isClosed_singleton
  have hf : (fun x => Φ x) = (fun x => Γ x) := hsub ⟨Φ, hΦ, he, rfl⟩
  have hg : (fun x => Ψ x) = (fun x => Γ x) := hsub ⟨Ψ, hΨ, he', rfl⟩
  exact ContinuousLinearMap.ext fun x => congrFun (hf.trans hg.symm) x

end PureSW
end