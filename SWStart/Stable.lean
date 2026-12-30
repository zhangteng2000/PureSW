import SWStart.FactorReduction

/-! Finite commutation conditions on compact sets are stable under strong convergence of self-adjoint decompositions. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace PureSW
variable {H X J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] {m : ℕ}

theorem stable_commuting (f : X → J → H →L[ℂ] H)
    (hf : ∀ a, ∃ (c : ℂ) (g : X → weakBall H), Continuous g ∧ ∀ t, f t a = c • ballOp (g t))
    (K : Set X) (hk : IsCompact K)
    {P : Fin m → H →L[ℂ] H} (hp : Partition P)
    {Q : ℕ → Fin m → H →L[ℂ] H} (hq : ∀ n, Partition (Q n))
    (ht : ∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (P i x)))
    (hex : ∀ t ∈ K, (∀ i a, Commute (P i) (f t a)) → False) :
    ∀ᶠ n in atTop, ∀ t ∈ K, (∀ i a, Commute (Q n i) (f t a)) → False := by
  let E := Fin m → H → H
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let G : Set (E × K) := {z | ∀ i a x y,
    ⟪f z.2.val a (z.1 i x),y⟫_ℂ = ⟪f z.2.val a x,z.1 i y⟫_ℂ}
  have hcl : IsClosed G := by
    simp only [G,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun a =>
      isClosed_iInter fun x => isClosed_iInter fun y => ?_
    obtain ⟨c,g,hg,he⟩ := hf a
    have hv (v : H) : Continuous (fun z : E × K => z.1 i v) :=
      (continuous_apply v).comp ((continuous_apply i).comp continuous_fst)
    have hg' : Continuous (fun z : E × K => g z.2.val) :=
      hg.comp (continuous_subtype_val.comp continuous_snd)
    simp only [he,smul_apply,inner_smul_left]
    exact isClosed_eq (continuous_const.mul (continuous_varying_left _ hg' _ (hv x) y))
      (continuous_const.mul (continuous_varying_right _ hg' x _ (hv y)))
  let coeP := fun R : Fin m → H →L[ℂ] H => (fun i x => R i x : E)
  have he (R : Fin m → H →L[ℂ] H) (hr : Partition R) :
      coeP R ∈ (Prod.fst '' G)ᶜ ↔ ∀ t ∈ K, (∀ i a, Commute (R i) (f t a)) → False := by
    constructor
    · intro h t ht hc
      apply h
      refine ⟨(coeP R,⟨t,ht⟩),?_,rfl⟩
      intro i a x y
      have hi : f t a (R i x) = R i (f t a x) := DFunLike.congr_fun (hc i a).eq.symm x
      change ⟪f t a (R i x),y⟫_ℂ = ⟪f t a x,R i y⟫_ℂ
      rw [hi,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hr.self]
    · rintro h ⟨⟨z,t⟩,hz,heq⟩
      change z = coeP R at heq
      subst z
      apply h _ t.property
      intro i a
      apply Commute.symm
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      have hh := hz i a x y
      change ⟪f t.val a (R i x),y⟫_ℂ = ⟪f t.val a x,R i y⟫_ℂ at hh
      conv at hh => rhs; rhs; rw [← hr.self i,ContinuousLinearMap.star_eq_adjoint]
      rw [ContinuousLinearMap.adjoint_inner_right] at hh
      exact hh
  have hl : Tendsto (fun n => coeP (Q n)) atTop (𝓝 (coeP P)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ht i x
  have ho := (isClosedMap_fst_of_compactSpace _ hcl).isOpen_compl
  filter_upwards [hl (ho.mem_nhds ((he P hp).mpr hex))] with n hn
  exact (he (Q n) (hq n)).mp hn

end PureSW
end