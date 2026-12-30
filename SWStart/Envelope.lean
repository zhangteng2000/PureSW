import SWStart.Model
import SWStart.Strong
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Compactify the space of extending representations in §2 using weak operator balls of radius ‖a‖ + 1.
    Take the pointwise weak operator closure of the actual representations. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Rep (A : Type u) (H : Type v) [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  A →⋆ₐ[ℂ] (H →L[ℂ] H)

abbrev Fields (A : Type u) (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  A → weakBall H

def fieldOp (p : Fields A H) (a : A) : H →L[ℂ] H :=
  ((‖a‖ + 1 : ℝ) : ℂ) • ballOp (p a)

theorem fieldOp_cont (a : A) (x y : H) :
    Continuous (fun p : Fields A H => ⟪y,fieldOp p a x⟫_ℂ) := by
  have hc := ((ballOp_continuous x y).comp (continuous_apply (A := fun _ : A => weakBall H) a)).star
  simp only [Function.comp_apply,Complex.star_def,inner_conj_symm] at hc
  simp only [fieldOp,smul_apply,inner_smul_right]
  exact continuous_const.mul hc

theorem fieldOp_injective : Function.Injective (fieldOp (A := A) (H := H)) := by
  intro p q h
  funext a
  have hne : ((‖a‖+1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have he : ballOp (p a) = ballOp (q a) :=
    smul_right_injective _ hne (congrFun h a)
  apply Subtype.ext
  funext z
  exact (ballOp_inner (p a) z.1 z.2).symm.trans (by rw [he]; exact ballOp_inner _ _ _)

def ExtendsOn (B : StarSubalgebra ℂ A) (ρ π : Rep A H) : Prop :=
  ∀ b ∈ B, π b = ρ b

def realization (B : StarSubalgebra ℂ A) (ρ : Rep A H) : Set (Fields A H) :=
  {p | ∃ π : Rep A H, ExtendsOn B ρ π ∧ ∀ a, fieldOp p a = π a}

theorem realize_rep (B : StarSubalgebra ℂ A) (ρ π : Rep A H) (h : ExtendsOn B ρ π) :
    ∃ p ∈ realization B ρ, ∀ a, fieldOp p a = π a := by
  have hball (a : A) : ∃ k : weakBall H, ((‖a‖+1 : ℝ) : ℂ) • ballOp k = π a := by
    let r := ‖a‖ + 1
    have hr : 0 < r := by unfold r; positivity
    have hn : ‖(r : ℂ)⁻¹ • π a‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Complex.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
      exact (NonUnitalStarAlgHom.norm_apply_le π a).trans
        (le_add_of_nonneg_right zero_le_one)
    obtain ⟨k,hk⟩ := ballOp_surj _ hn
    refine ⟨k,?_⟩
    rw [hk]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') _
  choose p hp using hball
  exact ⟨p,⟨π,h,hp⟩,hp⟩

abbrev Envelope (B : StarSubalgebra ℂ A) (ρ : Rep A H) :=
  ↥(closure (realization B ρ))

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

theorem compact_envelope : CompactSpace (Envelope B ρ) := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  exact isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def Xset : Set (Envelope B ρ) := {p | p.val ∈ realization B ρ}

theorem dense_Xset : Dense (Xset B ρ) := by
  intro p
  apply mem_closure_iff.mpr
  intro V hV hp
  obtain ⟨W,ho,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨q,hq,hqr⟩ := mem_closure_iff.mp p.property W ho hp
  exact ⟨⟨q,subset_closure hqr⟩,hq,hqr⟩

def observe (p : Envelope B ρ) (a : A) : H →L[ℂ] H := fieldOp p.val a

theorem observe_cont (a : A) (x y : H) :
    Continuous (fun p : Envelope B ρ => ⟪y,observe B ρ p a x⟫_ℂ) :=
  (fieldOp_cont a x y).comp continuous_subtype_val

theorem observe_inner (a : A) (x y : H) :
    Continuous (fun p : Envelope B ρ => ⟪observe B ρ p a x,y⟫_ℂ) := by
  simpa only [Complex.star_def,inner_conj_symm] using (observe_cont B ρ a x y).star

theorem envelope_identity (g h : Envelope B ρ → ℂ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ p ∈ Xset B ρ, g p = h p) (p : Envelope B ρ) : g p = h p :=
  closure_minimal (s := Xset B ρ) (fun t ht => he t ht)
    (isClosed_eq hg hh) (dense_Xset B ρ p)

theorem observe_add (p : Envelope B ρ) (a b : A) :
    observe B ρ p (a+b) = observe B ρ p a + observe B ρ p b := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [add_apply,inner_add_right]
  apply envelope_identity B ρ _ _ (observe_cont B ρ (a+b) v w)
    ((observe_cont B ρ a v w).add (observe_cont B ρ b v w)) _ p
  rintro t ⟨π,_,he⟩
  simp only [Pi.add_apply,observe,he,map_add π,add_apply,inner_add_right]

theorem observe_smul (p : Envelope B ρ) (r : ℂ) (a : A) :
    observe B ρ p (r • a) = r • observe B ρ p a := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [smul_apply,inner_smul_right]
  apply envelope_identity B ρ _ _ (observe_cont B ρ (r • a) v w)
    ((continuous_const (y := r)).mul (observe_cont B ρ a v w)) _ p
  rintro t ⟨π,_,he⟩
  simp only [Pi.mul_apply,observe,he,map_smul π,smul_apply,inner_smul_right]

theorem observe_restrict (p : Envelope B ρ) (b : A) (hb : b ∈ B) :
    observe B ρ p b = ρ b := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  apply envelope_identity B ρ _ _ (observe_cont B ρ b v w)
    (continuous_const (y := ⟪w,ρ b v⟫_ℂ)) _ p
  rintro t ⟨π,hπ,he⟩
  simp only [observe,he,hπ b hb]

theorem observe_star (p : Envelope B ρ) (a : A) :
    observe B ρ p (star a) = star (observe B ρ p a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  apply envelope_identity B ρ _ _ (observe_cont B ρ (star a) v w)
    (observe_inner B ρ a w v) _ p
  rintro t ⟨π,_,he⟩
  simp only [observe,he,map_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem observe_bound (p : Envelope B ρ) (a : A) (v : H) :
    ‖observe B ρ p a v‖ ≤ ‖a‖ * ‖v‖ := by
  let w := observe B ρ p a v
  have hh : ‖⟪w,w⟫_ℂ‖ ≤ ‖w‖ * (‖a‖ * ‖v‖) := by
    apply closure_minimal (s := Xset B ρ) _
      (isClosed_le (observe_cont B ρ a v w).norm
        (continuous_const (y := ‖w‖ * (‖a‖ * ‖v‖)))) (dense_Xset B ρ p)
    rintro t ⟨π,_,he⟩
    change ‖⟪w,fieldOp t.val a v⟫_ℂ‖ ≤ _
    rw [he a]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((π a).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg _))) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K] at hh
  change ‖(‖w‖ : ℂ)^2‖ ≤ _ at hh
  rw [norm_pow,Complex.norm_of_nonneg (norm_nonneg _)] at hh
  change ‖w‖ ≤ _
  nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg a) (norm_nonneg v)]

theorem observe_norm (p : Envelope B ρ) (a : A) : ‖observe B ρ p a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (observe_bound B ρ p a)

def observeLinear (p : Envelope B ρ) : A →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := observe B ρ p
      map_add' := observe_add B ρ p
      map_smul' := observe_smul B ρ p } 1 (fun a => by
        rw [one_mul]; exact observe_norm B ρ p a)

end PureSW
end