import SWStart.CornerMASA

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u
variable {E : Type u} [CStarAlgebra E]

/-- Only separable representations with a separating vector occur. The conclusion involves no extensions to A, retractions, or pure states. -/
def SeparatingFactorMASA : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (C : StarSubalgebra ℂ (K →L[ℂ] K)),
    FactorImage (commutantAlgebra C) → SeparatingUnit (commutantAlgebra C) →
      HasCentralizedMASA (commutantAlgebra C)

theorem diagonal_from_cyclic_factor [SeparableSpace E] (σ : Rep E H)
    [IsClosed ((⊤ : StarSubalgebra ℂ E) : Set E)]
    (h : SeparatingFactorMASA.{u})
    (hf : FactorImage ((⊤ : StarSubalgebra ℂ E).map σ))
    {x : H} (hx : ‖x‖ = 1) :
    ∃ u, ‖u‖ = 1 ∧ RestrictionFamily ⊤ σ u := by
  obtain ⟨K,_,_,_,τ,y,he,hd⟩ := cyclic_representation (unit_state σ hx)
  have hcont : Continuous (cyclicMap τ y) := by
    let T := (cyclicMap τ y).mkContinuous ‖y‖ (by
      intro a
      rw [mul_comm]
      exact ((τ a).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le τ a) (norm_nonneg _)))
    exact T.continuous
  let _ : SeparableSpace K := hd.separableSpace hcont

  have hy : ‖y‖ = 1 := by
    have h' := (vectorFunctional_norm τ y).symm.trans ((congrArg norm he).trans (unit_state σ hx).1)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  let B := (⊤ : StarSubalgebra ℂ E)
  have he' : vectorFunctional (σ.comp B.subtype) x = vectorFunctional (τ.comp B.subtype) y :=
    ContinuousLinearMap.ext fun b => DFunLike.congr_fun he.symm b.val
  obtain ⟨w,hw⟩ := match_vector _ _ _ _ he'
  have hm : Matched ⊤ σ τ x y w := hw
  have hsep : SeparatesOn ((⊤ : StarSubalgebra ℂ E) : Set E) (pureStates E) := by
    intro f g _ _ heq
    exact ContinuousLinearMap.ext fun b => heq b (by trivial)
  have ht := match_factor hsep hf hm hy hd
  have hco (v : K) : w (w.adjoint v) = v := by
    apply hd.induction_on v (p := fun t => w (w.adjoint t) = t)
      (isClosed_eq (w.continuous.comp w.adjoint.continuous) continuous_id)
    intro b
    change w (w.adjoint (τ b y)) = τ b y
    exact (congrArg w (hm.2.2.2.1 ⟨b,by trivial⟩)).trans (hm.2.2.1 ⟨b,by trivial⟩)
  exact pull_masa hm hco (h K _ (commutant_factor ht) (separating_of_cyclic hy hd))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u
variable {E : Type u} [CStarAlgebra E]

theorem restriction_from_masa [SeparableSpace E] (B : StarSubalgebra ℂ E)
    [IsClosed (B : Set E)] (τ : Rep E H)
    (h : SeparatingFactorMASA.{u}) (hf : FactorImage (B.map τ))
    {x : H} (hx : ‖x‖ = 1) :
    ∃ y, ‖y‖ = 1 ∧ RestrictionFamily B τ y := by
  let C := (⊤ : StarSubalgebra ℂ B)
  let σ := τ.comp B.subtype
  let _ : IsClosed (C : Set B) := isClosed_univ
  have he : C.map σ = B.map τ := by
    ext T
    constructor
    · rintro ⟨b,_,rfl⟩
      exact ⟨b.val,b.property,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨(⟨b,hb⟩ : B),by trivial,rfl⟩
  rw [← he] at hf
  obtain ⟨y,hy,F,hF,hm,hc⟩ := diagonal_from_cyclic_factor σ h hf hx
  refine ⟨y,hy,F,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hs,hi,hr,hd⟩ := hF p hp
    exact ⟨hs,hi,fun b => hr ⟨b,by trivial⟩,hd⟩
  · intro p hs hi hr
    exact hm p hs hi (fun b _ => hr _ b.property)
  · intro p hp T ht
    apply hc p hp
    rw [← he] at ht
    exact ht

theorem no_trace_of_masa (h : SeparatingFactorMASA.{u}) : NoTraceStep.{u} := by
  intro A _ B K _ _ _ τ hin _ _ _ _ _
  let _ : IsClosed (B : Set A) := hin.1
  let _ : SeparableSpace A := hin.2.1
  obtain ⟨x,hx⟩ := hin.2.2.2.2.1
  have hx' : ‖slot 0 x‖ = 1 := ((slot 0).norm_map x).trans hx
  obtain ⟨y,hy,hc⟩ := restriction_from_masa B (copiesRep τ) h
    (copies_factor B hin.2.2.2.2.2.2.1) hx'
  exact (exclude_restriction_family B τ hin hy hc).elim

theorem core_of_masa (h : SeparatingFactorMASA.{u}) : SeparableCase.{u} :=
  core_after_large (no_trace_of_masa h)

theorem main_of_masa (h : SeparatingFactorMASA.{u}) : MainStatement.{u} :=
  main_after_large (no_trace_of_masa h)

end PureSW
end