import SWStart.MatchFactor
import SWStart.Between

/-! Two factor representations inducing the same vector state become equivalent after countable amplification. We retain the second cyclic corner. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {A H K : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (σ : Rep A H) (τ : Rep A K)

structure TraceCorner (y : K) (q : K →L[ℂ] K) : Prop where
  self : star q = q
  square : q*q = q
  comm : ∀ b ∈ B, Commute q (τ b)
  fix : q y = y
  range : ∀ v, q v ∈ orbitSpace (τ.comp B.subtype) y

set_option maxHeartbeats 850000 in
theorem amplify_matched [SeparableSpace H] [SeparableSpace K]
    {x : H} {y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : FactorImage (B.map σ)) (hf' : FactorImage (B.map τ))
    {w : H →L[ℂ] K} (h : Matched B σ τ x y w) :
    (∃ U : Copies H ≃ₗᵢ[ℂ] Copies K,
      ∀ b ∈ B, ∀ z, U (copiesRep σ b z) = copiesRep τ b (U z)) ∧
    ∃ q, TraceCorner B τ y q := by
  let p := w.adjoint.comp w
  let q := w.comp w.adjoint
  obtain ⟨hw,hw',hw3⟩ := match_vects h
  have hps : star p = p := by
    unfold p
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hqs : star q = q := by
    unfold q
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hpi : p*p = p := by
    apply ContinuousLinearMap.ext
    intro v
    change w.adjoint (w (w.adjoint (w v))) = w.adjoint (w v)
    rw [hw3]
  have hqi : q*q = q := by
    apply ContinuousLinearMap.ext
    intro v
    exact hw3 (w.adjoint v)
  have hpx : p x = x := by change w.adjoint (w x) = _; rw [hw,hw']
  have hqy : q y = y := by change w (w.adjoint y) = _; rw [hw',hw]
  have hpn : p ≠ 0 := by intro hz; rw [hz,zero_apply,eq_comm] at hpx; simp [hpx] at hx
  have hqn : q ≠ 0 := by intro hz; rw [hz,zero_apply,eq_comm] at hqy; simp [hqy] at hy
  have hpc : ∀ a ∈ B.map σ, Commute p a :=
    pull_commutes_match h (T := 1) (fun _ _ => Commute.one_left _)
  have hqc : ∀ a ∈ B.map τ, Commute q a :=
    push_commutes h (T := 1) (fun _ _ => Commute.one_left _)
  obtain ⟨v,hv,hv',hvB⟩ := copies_full hf hpc hps hpi hpn
  obtain ⟨t,ht,ht',htB⟩ := copies_full hf' hqc hqs hqi hqn
  obtain ⟨U,hu⟩ := between_isometry w p q v t (fun _ => rfl) (fun _ => rfl) hw3 hv ht hv' ht'
  refine ⟨⟨U,?_⟩,q,hqs,hqi,fun b hb => hqc _ ⟨b,hb,rfl⟩,hqy,fun z => h.1 (w.adjoint z)⟩
  intro b hb z
  have h1 : Commute v (copiesRep σ b) := hvB _ ⟨b,hb,rfl⟩
  have h2 : Commute (star t) (copiesRep τ b) := by
    have hb' : star b ∈ B := star_mem (show b ∈ B from hb)
    have h' : Commute t (copiesRep τ (star b)) := htB _ ⟨star b,hb',rfl⟩
    have h'' := congrArg star h'.eq
    rw [star_mul,star_mul,map_star,star_star] at h''
    exact h''.symm
  have h3 (x : Copies H) :
      replicateOp w (copiesRep σ b x) = copiesRep τ b (replicateOp w x) :=
    lp.ext (funext fun i => h.2.2.2.2 ⟨b,hb⟩ (x i))
  rw [hu,hu,← mul_apply_eq_comp v,h1.eq,mul_apply_eq_comp,h3,← mul_apply_eq_comp,h2.eq,
    mul_apply_eq_comp]

end PureSW
end