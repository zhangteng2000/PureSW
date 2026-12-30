import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Star.Unitary

/-!
# Pure-state Stone–Weierstrass | 形式化起点

原稿 Theorem 1.2、Corollary 1.3、Proposition 4.2 的目标和两条归约。
本文件用 Prop 定义这些陈述，后续模块给出证明。
-/

open TopologicalSpace
open scoped ComplexOrder

noncomputable section
namespace PureSW

universe u

section General
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- 不预设单位元，以平方上的正性和范数为一刻画态。 -/
def states (A : Type u) [NonUnitalCStarAlgebra A] : Set (A →L[ℂ] ℂ) :=
  {φ | ‖φ‖ = 1 ∧ ∀ a : A, 0 ≤ φ (star a * a)}

/-- 纯态取实凸意义下的极点。 -/
def pureStates (A : Type u) [NonUnitalCStarAlgebra A] : Set (A →L[ℂ] ℂ) :=
  Set.extremePoints ℝ (states A)

/-- 两个泛函在 S 上一致就相等。 -/
def SeparatesOn (S : Set A) (F : Set (A →L[ℂ] ℂ)) : Prop :=
  ∀ ⦃φ ψ⦄, φ ∈ F → ψ ∈ F → (∀ x ∈ S, φ x = ψ x) → φ = ψ

/-- 原稿 Theorem 1.2 的陈述。B 不需要是理想，商只用其复线性子空间。 -/
def MainStatement : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (B : NonUnitalStarSubalgebra ℂ A),
    IsClosed (B : Set A) →
    SeparatesOn (B : Set A) (insert 0 (pureStates A)) →
    (SeparableSpace B ∨ SeparableSpace (A ⧸ B.toNonUnitalSubalgebra.toSubmodule)) →
    B = ⊤

theorem separatesOn_mono {S T : Set A} {F : Set (A →L[ℂ] ℂ)}
    (hST : S ⊆ T) (h : SeparatesOn S F) : SeparatesOn T F := by
  intro φ ψ hφ hψ hagree
  exact h hφ hψ fun x hx => hagree x (hST hx)

end General

section Unital
variable {A : Type u} [CStarAlgebra A]

/-- 原稿 Proposition 4.2，具有共同单位元的可分情形。 -/
def SeparableCase : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A →
    SeparatesOn (B : Set A) (pureStates A) → B = ⊤

/-- 与原稿的 C ∩ B 对应，这里把它视为 C 的子代数。 -/
abbrev inside (B C : StarSubalgebra ℂ A) : StarSubalgebra ℂ C :=
  B.comap C.subtype

theorem inside_closed (B C : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) :
    IsClosed (inside B C : Set C) :=
  hB.preimage (continuous_subtype_val : Continuous (fun x : C => (x : A)))

/-- §5 中间子代数的纯态有纯延拓，见 States.lean 中的 pure_extension。 -/
def PureExtension (C : StarSubalgebra ℂ A) [IsClosed (C : Set A)] : Prop :=
  ∀ φ ∈ pureStates C, ∃ Φ ∈ pureStates A, ∀ x : C, Φ x = φ x

/-- §5 中 B ⊆ C ⊆ A 时，分离性通过纯延拓下降到 C。 -/
theorem separates_inside_of_extension (B C : StarSubalgebra ℂ A)
    [IsClosed (C : Set A)] (hBC : B ≤ C)
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hext : PureExtension C) :
    SeparatesOn (inside B C : Set C) (pureStates C) := by
  intro φ ψ hφ hψ hagree
  obtain ⟨Φ, hΦ, hΦφ⟩ := hext φ hφ
  obtain ⟨Ψ, hΨ, hΨψ⟩ := hext ψ hψ
  have h : Φ = Ψ := by
    apply hsep hΦ hΨ
    intro x hx
    let y : C := ⟨x, hBC hx⟩
    exact (hΦφ y).trans ((hagree y hx).trans (hΨψ y).symm)
  apply ContinuousLinearMap.ext
  intro x
  rw [← hΦφ x, ← hΨψ x, h]

/-- 给定可分的中间子代数和纯延拓，把 B 可分分支归约到 Proposition 4.2。
    预期取 C 为 C*(B,a)。 -/
theorem eq_top_of_local_extensions (core : SeparableCase.{u})
    (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hlocal : ∀ a : A, ∃ (C : StarSubalgebra ℂ A) (hc : IsClosed (C : Set A)),
      B ≤ C ∧ a ∈ C ∧ SeparableSpace C ∧ @PureExtension A _ C hc) :
    B = ⊤ := by
  apply StarSubalgebra.eq_top_iff.mpr
  intro a
  obtain ⟨C, hc, hBC, ha, hCs, hext⟩ := hlocal a
  let _ : IsClosed (C : Set A) := hc
  have h := core C (inside B C) (inside_closed B C hB) hCs
    (separates_inside_of_extension B C hBC hsep hext)
  exact (StarSubalgebra.eq_top_iff.mp h) ⟨a, ha⟩

/-- §5 商可分分支的最后一步。由引理 5.1 取到 C，所需的满射性写成 A=B+C。
    无须在收尾时携带等距性。引理 5.1 的证明内部仍需要等距性。 -/
theorem eq_top_of_reflection (core : SeparableCase.{u})
    (B C : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    [IsClosed (C : Set A)] (hCs : SeparableSpace C)
    (hsep : SeparatesOn (inside B C : Set C) (pureStates C))
    (hcover : ∀ a : A, ∃ c : C, a - (c : A) ∈ B) : B = ⊤ := by
  have h := core C (inside B C) (inside_closed B C hB) hCs hsep
  apply StarSubalgebra.eq_top_iff.mpr
  intro a
  obtain ⟨c, hac⟩ := hcover a
  have hcb : (c : A) ∈ B := (StarSubalgebra.eq_top_iff.mp h) c
  have hadd : a - (c : A) + (c : A) ∈ B := B.add_mem hac hcb
  rw [sub_add_cancel] at hadd
  exact hadd

/-- 商范数与到子空间距离的等式，应用于 §5 的两种商。 -/
theorem quotient_norm_eq_infDist (V : Submodule ℂ A) (x : A) :
    ‖V.mkQ x‖ = Metric.infDist x (V : Set A) :=
  QuotientAddGroup.norm_mk (S := V.toAddSubgroup) x

/-- 自然映射从 C 到 A/B 满射时，得到收尾所需的 A=B+C。 -/
theorem cover_of_surjective (B C : StarSubalgebra ℂ A)
    (hs : Function.Surjective (fun c : C => B.toSubalgebra.toSubmodule.mkQ (c : A))) :
    ∀ a : A, ∃ c : C, a - (c : A) ∈ B := by
  intro a
  obtain ⟨c, hc⟩ := hs (B.toSubalgebra.toSubmodule.mkQ a)
  exact ⟨c, (Submodule.Quotient.eq B.toSubalgebra.toSubmodule).mp hc.symm⟩

/-- 右轨道中的乘法先在 A 中进行，再投影到 Banach 商。 -/
def rightOrbit (B : StarSubalgebra ℂ A) (a : A) : Set (A ⧸ B.toSubalgebra.toSubmodule) :=
  Set.range fun u : unitary B => B.toSubalgebra.toSubmodule.mkQ (a * u.val.val)

/-- 原稿 Corollary 1.3 的陈述。 -/
def LocalStatement : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparatesOn (B : Set A) (pureStates A) →
    ∀ a : A, IsSelfAdjoint a → (a ∈ B ↔ IsSeparable (rightOrbit B a))

/-- 推论 1.3 的正向。此方向不需要自伴性，也不需要分离性。 -/
theorem rightOrbit_separable_of_mem (B : StarSubalgebra ℂ A) {a : A} (ha : a ∈ B) :
    IsSeparable (rightOrbit B a) := by
  apply (Set.countable_singleton (0 : A ⧸ B.toSubalgebra.toSubmodule)).isSeparable.mono
  rintro _ ⟨u, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero B.toSubalgebra.toSubmodule).mpr
    (B.mul_mem ha u.val.property)

end Unital

/-- Proposition 4.2 第三步的通用部分。给定开稠密性，同时令可数多个非负量为零。 -/
theorem exists_common_zero {X ι : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] [Countable ι] (f : ι → X → ℝ)
    (hn : ∀ i x, 0 ≤ f i x)
    (ho : ∀ i ε, 0 < ε → IsOpen {x | f i x < ε})
    (hd : ∀ i ε, 0 < ε → Dense {x | f i x < ε}) :
    ∃ x : X, ∀ i, f i x = 0 := by
  let U : ι × ℕ → Set X := fun p => {x | f p.1 x < 1 / ((p.2 : ℝ) + 1)}
  have hp (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)
  have hU : Dense (⋂ p, U p) :=
    dense_iInter_of_isOpen (fun p => ho p.1 _ (hp p.2)) (fun p => hd p.1 _ (hp p.2))
  obtain ⟨x, hx⟩ := hU.nonempty
  refine ⟨x, fun i => le_antisymm (le_of_not_gt ?_) (hn i x)⟩
  intro hpos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact (not_lt_of_ge hk.le) (Set.mem_iInter.mp hx (i, k))

end PureSW
end
