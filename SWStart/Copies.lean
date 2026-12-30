import SWStart.FactorReduction
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Construct a representation coordinatewise on a countable Hilbert direct sum and prove separability. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Copies (H : Type*) [NormedAddCommGroup H] : Type _ := ↥(lp (fun _ : ℕ => H) 2)

def slot (i : ℕ) : H →ₗᵢ[ℂ] Copies H where
  toLinearMap := (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 i).toLinearMap
  norm_map' x := by
    change ‖lp.single (E := fun _ : ℕ => H) 2 i x‖ = ‖x‖
    exact lp.norm_single (E := fun _ : ℕ => H) (p := 2) (by simp) i x

omit [CompleteSpace H] in
theorem slot_eq (i : ℕ) (x : H) :
    slot i x = lp.single (E := fun _ : ℕ => H) 2 i x := rfl

omit [CompleteSpace H] in
theorem slot_inner (i : ℕ) (y : H) (x : Copies H) :
    ⟪slot i y,x⟫_ℂ = ⟪y,x i⟫_ℂ := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ => H) i y x

omit [CompleteSpace H] in
theorem copies_sum (x : Copies H) : HasSum (fun i => slot i (x i)) x :=
  lp.hasSum_single (E := fun _ : ℕ => H) (p := 2) (by simp) x

omit [CompleteSpace H] in
theorem copies_ext {S T : Copies H →L[ℂ] Copies H}
    (h : ∀ i x, S (slot i x) = T (slot i x)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hs := (copies_sum x).map S S.continuous
  have ht := (copies_sum x).map T T.continuous
  apply hs.unique
  simpa only [Function.comp_def, h] using ht

omit [CompleteSpace H] in
theorem copies_separable [SeparableSpace H] : SeparableSpace (Copies H) := by
  let S : Set (Copies H) := ⋃ i, range (slot i : H → Copies H)
  have hs : IsSeparable S := IsSeparable.iUnion fun i => isSeparable_range (slot i).continuous
  apply isSeparable_univ_iff.mp
  apply (show IsSeparable (closure (Submodule.span ℂ S : Set (Copies H))) from hs.span.closure).mono
  intro x _
  apply mem_closure_of_tendsto (copies_sum x)
  exact Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span (mem_iUnion.mpr ⟨i,mem_range_self _⟩)

def repeatVector (T : H →L[ℂ] H) (x : Copies H) : Copies H :=
  ⟨fun i => T (x i),by
    have h₂ : 0 < (2 : ℝ≥0∞).toReal := by simp
    have h : ∀ i, ‖T (x i)‖ ≤ ‖(‖T‖ • x) i‖ := by
      intro i
      rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      exact T.le_opNorm _
    apply memℓp_gen
    exact Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i => Real.rpow_le_rpow (norm_nonneg _) (h i) h₂.le)
      ((lp.memℓp (‖T‖ • x)).summable h₂)⟩

def repeatOp (T : H →L[ℂ] H) : Copies H →L[ℂ] Copies H :=
  LinearMap.mkContinuous
    ({ toFun := repeatVector T
       map_add' := fun x y => lp.ext (funext fun i => map_add T (x i) (y i))
       map_smul' := fun c x => lp.ext (funext fun i => map_smul T c (x i)) } :
      Copies H →ₗ[ℂ] Copies H) ‖T‖ (by
        intro x
        have he : ‖‖T‖ • x‖ = ‖T‖ * ‖x‖ := by
          rw [norm_smul,Real.norm_of_nonneg (norm_nonneg T)]
        rw [← he]
        apply lp.norm_mono (by simp)
        intro i
        rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
        exact T.le_opNorm _)

omit [CompleteSpace H] in
theorem repeat_apply (T : H →L[ℂ] H) (x : Copies H) (i : ℕ) : repeatOp T x i = T (x i) := rfl

omit [CompleteSpace H] in
theorem repeat_slot (T : H →L[ℂ] H) (i : ℕ) (x : H) :
    repeatOp T (slot i x) = slot i (T x) := by
  apply lp.ext
  funext j
  rw [repeat_apply,slot_eq,slot_eq,lp.coeFn_single,lp.coeFn_single]
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

def copiesRep (σ : Rep A H) : Rep A (Copies H) where
  toFun a := repeatOp (σ a)
  map_zero' := by
    apply copies_ext
    intro i x
    simp only [map_zero,repeat_slot,zero_apply]
  map_one' := by
    apply copies_ext
    intro i x
    simp only [map_one,repeat_slot,one_apply_eq_self]
  map_add' := by
    intro a b
    apply copies_ext
    intro i x
    simp only [map_add,repeat_slot,add_apply]
  map_mul' := by
    intro a b
    apply copies_ext
    intro i x
    simp only [map_mul,repeat_slot,mul_apply_eq_comp]
  commutes' := by
    intro c
    apply copies_ext
    intro i x
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,repeat_slot,smul_apply,
      one_apply_eq_self,map_smul,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]
  map_star' := by
    intro a
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    apply ext_inner_left ℂ
    intro y
    rw [repeat_apply,map_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← slot_inner i (σ a y) x,← slot_inner i y]
    change ⟪slot i (σ a y),x⟫_ℂ = ⟪slot i y,star (repeatOp (σ a)) x⟫_ℂ
    rw [← repeat_slot,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem copies_slot (σ : Rep A H) (a : A) (i : ℕ) (x : H) :
    copiesRep σ a (slot i x) = slot i (σ a x) := repeat_slot _ _ _

end PureSW
end