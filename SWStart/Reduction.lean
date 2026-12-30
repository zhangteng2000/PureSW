import SWStart.Quotient
import SWStart.States

/-! §5 共幺情形。B 可分的分支只依赖命题 4.2。 -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

theorem eq_top_of_separable_B (core : SeparableCase.{u})
    (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (hBs : SeparableSpace B)
    (hsep : SeparatesOn (B : Set A) (pureStates A)) : B = ⊤ := by
  refine eq_top_of_local_extensions core B hB hsep ?_
  intro a
  let s : Set A := (B : Set A) ∪ {a}
  let _ : SeparableSpace B := hBs
  have hs : IsSeparable s :=
    (IsSeparable.of_subtype (B : Set A)).union (Set.countable_singleton a).isSeparable
  let C := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hsub : s ⊆ (C : Set A) :=
    (StarAlgebra.subset_adjoin ℂ s).trans (StarSubalgebra.le_topologicalClosure _)
  have hc : IsClosed (C : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  let _ : IsClosed (C : Set A) := hc
  exact ⟨C, hc, fun _ hx => hsub (Or.inl hx), hsub (Or.inr rfl),
    generated_separable s hs, pure_extension C⟩

/-- 若 A 可分，B 自动可分。 -/
theorem separable_of_ambient (B : StarSubalgebra ℂ A) [SeparableSpace A] :
    SeparableSpace B :=
  (IsSeparable.of_separableSpace (B : Set A)).separableSpace

/-- 引理 5.1 需要保持分离性的部分。这里把它与等距及满射分开。 -/
def ReflectsSeparation (B : StarSubalgebra ℂ A) : Prop :=
  ∃ s : Set A, IsSeparable s ∧
    ∀ (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)], SeparableSpace C →
      s ⊆ (C : Set A) → PreservesDistance B C → Function.Surjective (quotientMap B C) →
      SeparatesOn (inside B C : Set C) (pureStates C)

/-- 给出引理 5.1 中的度量构造后，仅通过显式参数使用剩余的分离性结论。 -/
theorem eq_top_of_separable_quotient (core : SeparableCase.{u})
    (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hq : SeparableSpace (Q B)) (href : ReflectsSeparation B) : B = ⊤ := by
  obtain ⟨s, hs, hh⟩ := href
  obtain ⟨C, hc, hsc, hsub, hd, hsur⟩ := quotient_hull B hB hq s hs
  let _ : IsClosed (C : Set A) := hc
  exact eq_top_of_reflection core B C hB hsc (hh C hsc hsub hd hsur)
    (cover_of_quotientMap B C hsur)

def UnitalCase : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A), IsClosed (B : Set A) →
    SeparatesOn (B : Set A) (pureStates A) →
    (SeparableSpace B ∨ SeparableSpace (Q B)) → B = ⊤

theorem unital_of_core_and_reflection (core : SeparableCase.{u})
    (href : ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
      IsClosed (B : Set A) → SeparatesOn (B : Set A) (pureStates A) →
        SeparableSpace (Q B) → ReflectsSeparation B) : UnitalCase.{u} := by
  intro A _ B hB hsep hs
  rcases hs with hb | hq
  · exact eq_top_of_separable_B core B hB hb hsep
  · exact eq_top_of_separable_quotient core B hB hq (href A B hB hsep hq)

end PureSW
end