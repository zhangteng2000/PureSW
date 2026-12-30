import SWStart.Unitization
import SWStart.Local
import SWStart.RightAction

/-! 定理 1.2 与推论 1.3 的关系，以及剩余输入的精确陈述。 -/
noncomputable section
open TopologicalSpace Set
open scoped ComplexStarModule
namespace PureSW
universe u

/-- 定理的一般情形蕴含共幺版本。 -/
theorem unital_of_main (hm : MainStatement.{u}) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  have ht := hm A B.toNonUnitalStarSubalgebra hB ((separates_insert_zero_iff B).mpr hsep) hs
  apply StarSubalgebra.toNonUnitalStarSubalgebra_injective
  exact ht

theorem local_of_main (hm : MainStatement.{u}) : LocalStatement.{u} :=
  local_of_unital (unital_of_main hm)

/-- 反向归约。只要 B 或 A/B 可分，每个右轨道都可分。
    对任意元素的实部和虚部分别应用局部判别。 -/
theorem unital_of_local (hl : LocalStatement.{u}) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  have horb (a : A) : IsSeparable (rightOrbit B a) := by
    rcases hs with hb | hq
    · let _ : SeparableSpace B := hb
      let _ : SeparableSpace (unitary B) :=
        (IsSeparable.of_separableSpace (unitary B : Set B)).separableSpace
      exact isSeparable_range ((subspace B).continuous_mkQ.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)))
    · let _ : SeparableSpace (Q B) := hq
      exact IsSeparable.of_separableSpace _
  have hsa (a : A) (ha : IsSelfAdjoint a) : a ∈ B :=
    (hl A B hB hsep a ha).mpr (horb a)
  apply StarSubalgebra.eq_top_iff.mpr
  intro a
  have hr : (ℜ a : A) ∈ B := hsa _ (ℜ a).property
  have hi : (ℑ a : A) ∈ B := hsa _ (ℑ a).property
  have ha : (ℜ a : A) + Complex.I • (ℑ a : A) ∈ B := B.add_mem hr ((subspace B).smul_mem Complex.I hi)
  rw [realPart_add_I_smul_imaginaryPart] at ha
  exact ha

theorem main_iff_unital : MainStatement.{u} ↔ UnitalCase.{u} :=
  ⟨unital_of_main, main_of_unital⟩

theorem main_iff_local : MainStatement.{u} ↔ LocalStatement.{u} :=
  ⟨local_of_main, fun h => main_of_unital (unital_of_local h)⟩

/-- 第 5 节中的纯态分离性传递。这里 D 为已经构造出的可数右作用族。
    C 满足商范数的距离等式，且到商的自然映射满射。 -/
def TransferStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparatesOn (B : Set A) (pureStates A) →
    SeparableSpace (Q B) → ∀ D : Set (unitary B), D.Countable → DenseRightFamily B D →
    ∀ (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)], SeparableSpace C →
    (∀ v ∈ D, v.val.val ∈ C) → PreservesDistance B C → Function.Surjective (quotientMap B C) →
    SeparatesOn (inside B C : Set C) (pureStates C)

theorem reflects_of_transfer (ht : TransferStep.{u})
    {A : Type u} [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A)) (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hq : SeparableSpace (Q B)) : ReflectsSeparation B := by
  obtain ⟨D,hd,hf⟩ := countable_right_family B hB hq
  let s : Set A := (fun v : unitary B => v.val.val) '' D
  refine ⟨s, (hd.image _).isSeparable, ?_⟩
  intro C _ hc hs hdist hsur
  exact ht A B hB hsep hq D hd hf C hc (fun v hv => hs ⟨v,hv,rfl⟩) hdist hsur

/-- 终点是条件证明。仅在给出命题 4.2 和分离性传递后得到定理 1.2。 -/
theorem main_of_core_and_transfer (core : SeparableCase.{u})
    (ht : TransferStep.{u}) : MainStatement.{u} :=
  main_of_core_and_reflection core (fun _ _ => reflects_of_transfer ht)

theorem local_of_core_and_transfer (core : SeparableCase.{u})
    (ht : TransferStep.{u}) : LocalStatement.{u} :=
  local_of_main (main_of_core_and_transfer core ht)

end PureSW
end
