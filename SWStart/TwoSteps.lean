import SWStart.Contractive
import SWStart.FactorPoint

/-! 由向量泛函的范数可分性分成两个分支。归约定理分别以两个分支的存在性结论为参数。 -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def SmallFiber (B : StarSubalgebra ℂ A) (σ : Rep A K) : Prop :=
  IsSeparable (vectorSet B (copiesRep σ))

def HasRetraction (B : StarSubalgebra ℂ A) (σ : Rep A K) : Prop :=
  ∃ F : A →L[ℂ] (K →L[ℂ] K), ‖F‖ ≤ 1 ∧
    (∀ b ∈ B, F b = σ b) ∧ ∀ a, DoubleCommutes (B.map σ) (F a)

def AllFactors (B : StarSubalgebra ℂ A) (σ : Rep A K) : Prop :=
  ∀ π : Rep A K, ExtendsOn B σ π → FactorImage ((⊤ : StarSubalgebra ℂ A).map π)

def AllLinked (B : StarSubalgebra ℂ A) (σ : Rep A K) : Prop :=
  ∀ π ρ : Rep A K, ExtendsOn B σ π → ExtendsOn B σ ρ → ¬ NoIntertwiner π ρ

/-- 范数可分分支中的实际结论，无须平坦性输入。 -/
theorem small_fiber_factors (B : StarSubalgebra ℂ A) {σ : Rep A K}
    (hin : FactorInputs B σ) (hsmall : SmallFiber B σ) :
    NormPoint B (copiesRep σ) ∧ AllFactors B σ ∧ AllLinked B σ := by
  obtain ⟨hB,hA,hsep,hK,⟨x,hx⟩,_,hc,_,_⟩ := hin
  let _ : IsClosed (B : Set A) := hB
  let _ : SeparableSpace A := hA
  let _ : SeparableSpace K := hK
  let _ : SeparableSpace (Copies K) := copies_separable
  have hp := point_of_separable B (copiesRep σ) hsmall
  refine ⟨hp,fun _ he => factor_at_norm_point B hsep hc hx hp he,?_⟩
  intro π ρ hπ hρ h
  have h1 : ExtendsOn B (copiesRep σ) (copiesRep π) :=
    fun b hb => congrArg repeatOp (hπ b hb)
  have h2 : ExtendsOn B (copiesRep σ) (copiesRep ρ) :=
    fun b hb => congrArg repeatOp (hρ b hb)
  have hx' : ‖slot 0 x‖ = 1 := ((slot 0).norm_map x).trans hx
  exact no_disjoint_at_point B (copiesRep σ) hsep (copies_shift_model σ) hp hx' h1 h2
    (model_shifts B _ (copies_shift_model π)).1 (model_shifts B _ (copies_shift_model ρ)).1
    (copies_disjoint h)

/-- 范数不可分分支中已经能得到不交的延拓族。 -/
theorem large_fiber_disjoint (B : StarSubalgebra ℂ A) {σ : Rep A K}
    (hin : FactorInputs B σ) (hlarge : ¬ SmallFiber B σ) :
    DisjointSupply B (copiesRep (copiesRep σ)) := by
  obtain ⟨_,_,_,hK,_,_,hc,_,_⟩ := hin
  let _ : SeparableSpace K := hK
  let _ : SeparableSpace (Copies K) := copies_separable
  exact disjoint_of_nonseparable B (copies_factor B hc) hlarge

/-- 向量泛函集范数可分的分支。也可以从这些假设直接得出矛盾。 -/
def RetractionStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → SmallFiber B σ → NormPoint B (copiesRep σ) →
    AllFactors B σ → AllLinked B σ → HasRetraction B σ

/-- 向量泛函集范数不可分的分支。只要求在已构造了不交延拓族的情况下选到平坦延拓。 -/
def LargeFlatStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → (¬ SmallFiber B σ) → DisjointSupply B (copiesRep (copiesRep σ)) →
    ∃ ρ : Rep A (Copies K), ExtendsOn B (copiesRep σ) ρ ∧ AbelianFlat (copiesRep ρ)

theorem core_of_two_steps (hr : RetractionStep.{u}) (hf : LargeFlatStep.{u}) :
    SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  by_contra hn
  obtain ⟨K,_,_,_,_,σ,x,hx,hp,hc,hd,ht⟩ := proper_diffuse_factor B hsep hn
  have hin : FactorInputs B σ := ⟨hB,hA,hsep,inferInstance,⟨x,hx⟩,hp,hc,hd,ht⟩
  by_cases h : SmallFiber B σ
  · obtain ⟨hz,hfac,hl⟩ := small_fiber_factors B hin h
    obtain ⟨F,hF,hfix,hval⟩ := hr A B K σ hin h hz hfac hl
    exact retract_rigidity B σ hsep F hF hfix hval hp
  · obtain ⟨ρ,he,hflat⟩ := hf A B K σ hin h (large_fiber_disjoint B hin h)
    exact h (norm_branch_of_flat B hin he hflat).1

theorem main_of_two_steps (hr : RetractionStep.{u}) (hf : LargeFlatStep.{u}) :
    MainStatement.{u} := main_of_core (core_of_two_steps hr hf)

theorem local_of_two_steps (hr : RetractionStep.{u}) (hf : LargeFlatStep.{u}) :
    LocalStatement.{u} := local_of_core (core_of_two_steps hr hf)

end PureSW
end