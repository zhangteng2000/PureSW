import SWStart.Remaining
import SWStart.CopiesFactor
import SWStart.CentralSupply

/-! 明确区分第 3 节的中心存在性以及第 4 节的平坦性输入。
    以下凡带有这两个参数的结论，均为条件蕴含。 -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]

theorem central_flat_obstruction [SeparableSpace A] [SeparableSpace K]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {σ : Rep A K} (hc : FactorImage (B.map σ)) {x : K} (hx : ‖x‖ = 1)
    (hz : CentralSupply B (copiesRep σ)) {ρ : Rep A (Copies K)}
    (he : ExtendsOn B (copiesRep σ) ρ) : ¬ AbelianFlat (copiesRep ρ) := by
  let _ : SeparableSpace (Copies K) := copies_separable
  let _ : SeparableSpace (Copies (Copies K)) := copies_separable
  have hs := disjoint_of_central B (copies_factor B hc) hz
  have hs' : DisjointSupply B (copiesRep ρ) := by
    intro m
    obtain ⟨π,hp,hd⟩ := hs m
    refine ⟨π,?_,hd⟩
    intro i b hb
    rw [hp i b hb]
    exact congrArg repeatOp (he b hb).symm
  let y := slot 0 (slot 0 x)
  have hy : ‖y‖ = 1 := by unfold y; rw [LinearIsometry.norm_map,LinearIsometry.norm_map,hx]
  exact fun hf => contradiction_of_shift B _ hsep (copies_shift_model ρ) hs' hf hy

/-- 两个后续命题共同使用的输入。 -/
def FactorInputs (B : StarSubalgebra ℂ A) (σ : Rep A K) : Prop :=
  IsClosed (B : Set A) ∧ SeparableSpace A ∧ SeparatesOn (B : Set A) (pureStates A) ∧
    SeparableSpace K ∧ (∃ x : K, ‖x‖ = 1) ∧ ProperRestriction B σ ∧
    FactorImage (B.map σ) ∧ DiffuseImage (B.map σ) ∧ Nontrivial (Xset B σ)

/-- 对任意自然数 n，存在一个延拓，具有 n 个两两正交的非零中心投影。 -/
def CenterStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → CentralSupply B (copiesRep σ)

/-- 在同一限制上选取一个延拓，使其可数放大满足矩阵系数平坦性估计。 -/
def FlatStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : Rep A K),
    FactorInputs B σ → ∃ ρ : Rep A (Copies K),
      ExtendsOn B (copiesRep σ) ρ ∧ AbelianFlat (copiesRep ρ)

theorem core_of_center_flat (hz : CenterStep.{u}) (hf : FlatStep.{u}) : SeparableCase.{u} := by
  intro A _ B hB hA hsep
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  by_contra hn
  obtain ⟨K,_,_,_,_,σ,x,hx,hp,hc,hd,ht⟩ := proper_diffuse_factor B hsep hn
  have hin : FactorInputs B σ := ⟨hB,hA,hsep,inferInstance,⟨x,hx⟩,hp,hc,hd,ht⟩
  obtain ⟨ρ,he,hflat⟩ := hf A B K σ hin
  exact central_flat_obstruction B hsep hc hx (hz A B K σ hin) he hflat

theorem main_of_center_flat (hz : CenterStep.{u}) (hf : FlatStep.{u}) : MainStatement.{u} :=
  main_of_core (core_of_center_flat hz hf)

theorem local_of_center_flat (hz : CenterStep.{u}) (hf : FlatStep.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_center_flat hz hf)

end PureSW
end