import SWStart.FinitePinching

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}


abbrev repeatHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  copiesRep (H := H) (A := H →L[ℂ] H) (StarAlgHom.id ℂ (H →L[ℂ] H))

theorem repeatHom_inj : Function.Injective (repeatHom H) := by
  intro a b h
  change repeatOp a = repeatOp b at h
  apply ContinuousLinearMap.ext
  intro x
  apply (slot 0 : H →ₗᵢ[ℂ] Copies H).injective
  rw [← repeat_slot,← repeat_slot,h]

theorem amplified_double (C : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : Copies H →L[ℂ] Copies H}
    (hd : DoubleCommutes ((commutantAlgebra C).map (repeatHom H)) T) :
    T ∈ (commutantAlgebra C).map (repeatHom H) := by
  let S := (slot 0 : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
    (T.comp (slot 0).toContinuousLinearMap)
  have he (x : H) : S x = T (slot 0 x) 0 := slot_adjoint 0 _
  have hs (i : ℕ) (x : H) : T (slot i x) = slot i (S x) := by
    have hc : Commute (blockUnit i) T := by
      apply hd
      rintro _ ⟨b,_,rfl⟩
      exact block_commute i _
    have h0 : blockUnit i (slot 0 x) = slot i x := by
      rw [block_apply,slot_eq 0,lp.coeFn_single,Pi.single_eq_same]
    rw [← h0]
    have h' : T (blockUnit i (slot 0 x)) = blockUnit i (T (slot 0 x)) :=
      DFunLike.congr_fun hc.eq.symm _
    rw [h',block_apply,he]
  have hcomp (a : H →L[ℂ] H) (hc : Commute T (repeatOp a)) : Commute S a := by
    apply ContinuousLinearMap.ext
    intro x
    apply (slot 0 : H →ₗᵢ[ℂ] Copies H).injective
    change slot 0 (S (a x)) = slot 0 (a (S x))
    rw [← hs,← repeat_slot,← repeat_slot,← hs]
    exact DFunLike.congr_fun hc.eq _

  have hc : S ∈ commutantAlgebra C := by
    apply commutant_iff.mpr
    intro a ha
    apply hcomp
    apply Commute.symm
    apply hd
    rintro _ ⟨b,hb,rfl⟩
    exact ((commutant_iff.mp hb a ha).symm).map (repeatHom H)
  refine ⟨S,hc,copies_ext ?_⟩
  intro i x
  change repeatOp S (slot i x) = T (slot i x)
  rw [repeat_slot,hs]

theorem normal_of_amplified
    (h : HasCentralizedMASA (R.map (repeatHom H))) : NormalDiagonal R := by
  obtain ⟨x,hx,D,hle,ha,hm,hc⟩ := h
  let f := repeatHom H
  refine ⟨D.comap f,?_,?_,?_,x,hx,?_⟩
  · intro d hd
    obtain ⟨d',hd',he⟩ := hle (show f d ∈ D from hd)
    exact repeatHom_inj he ▸ hd'
  · intro d hd e he
    apply repeatHom_inj
    change f (d*e) = f (e*d)
    rw [map_mul,map_mul]
    exact ha (f d) hd (f e) he
  · intro p hp hcom
    change f p ∈ D
    apply hm _ ⟨p,hp,rfl⟩
    intro d hd
    obtain ⟨a,_,rfl⟩ := hle hd
    exact (hcom a hd).map f
  · intro d hd a ha'
    change ⟪x,f (d*a) x⟫_ℂ = ⟪x,f (a*d) x⟫_ℂ
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    exact hc (f d) hd (f a) ⟨a,ha',rfl⟩

theorem wide_amplified (C : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Wide (commutantAlgebra ((commutantAlgebra C).map (repeatHom H))) := by
  let R := commutantAlgebra C
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let π : Rep R H := R.subtype
  have he : R.map (repeatHom H) = (⊤ : StarSubalgebra ℂ R).map (copiesRep π) := by
    ext T
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,by trivial,rfl⟩
    · rintro ⟨a,_,rfl⟩
      exact ⟨a.val,a.property,rfl⟩
  change Wide (commutantAlgebra (R.map (repeatHom H)))
  rw [he]
  exact wide_of_shift _ _ (copies_shift_model π)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normal_of_detect [SeparableSpace H] {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : DetectCuts (Copies H)) (hs : SeparatingUnit (commutantAlgebra C)) :
    NormalDiagonal (commutantAlgebra C) := by
  let _ : SeparableSpace (Copies H) := copies_separable
  let M := (commutantAlgebra C).map (repeatHom H)
  have he : commutantAlgebra (commutantAlgebra M) = M := by
    apply le_antisymm
    · intro T ht
      exact amplified_double C (fun _ hu => (commutant_iff.mp ht _
        (commutant_iff.mpr hu)).symm)
    · intro T ht
      exact commutant_iff.mpr fun _ h => (commutant_iff.mp h _ ht).symm
  have hw : Wide (commutantAlgebra (commutantAlgebra (commutantAlgebra M))) := by
    rw [commutant_triple]
    exact wide_amplified C
  obtain ⟨x,hx,_⟩ := hs
  have hx' : ‖slot 0 x‖ = 1 := ((slot 0).norm_map _).trans hx
  apply normal_of_amplified
  change HasCentralizedMASA M
  rw [← he]
  exact masa_of_local (local_of_approximate hw (approx_of_detect h)) hx'

universe u

def UniformCutDetection : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H], DetectCuts H

theorem normal_step_of_detect (h : UniformCutDetection.{u}) : NormalDiagonalStep.{u} := by
  intro K _ _ _ _ C _ hs
  let _ : SeparableSpace (Copies K) := copies_separable
  exact normal_of_detect (h _) hs

theorem no_trace_of_detect (h : UniformCutDetection.{u}) : NoTraceStep.{u} :=
  no_trace_of_normal (normal_step_of_detect h)

theorem core_of_detect (h : UniformCutDetection.{u}) : SeparableCase.{u} :=
  core_after_large (no_trace_of_detect h)

theorem main_of_detect (h : UniformCutDetection.{u}) : MainStatement.{u} :=
  main_after_large (no_trace_of_detect h)

end PureSW
end