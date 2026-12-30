import SWStart.ShiftOrbit
import SWStart.SmallChain

/-! Preserve the open neighborhood and the matrix coefficient estimates at the same finite level, then assemble pairwise disjoint representations. -/
noncomputable section
open Set Filter TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (τ : Rep A H) [SeparableSpace A] [SeparableSpace H]
    [IsClosed (B : Set A)]

theorem dense_of_shift (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hshift : ShiftModel τ) (hsup : DisjointSupply B τ) (hf : AbelianFlat τ)
    {e : H} (he : ‖e‖ = 1) : DenseTests (extRep B τ) e := by
  intro x y ε hε p
  apply mem_closure_iff.mpr
  intro V hv hV
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (orbit_dense_shift B τ hsep hshift p) V hv hV
  obtain ⟨D,hm,⟨m,P,hp⟩,hc,hl,hs⟩ := orbit_small_chain B τ hsep hf hz' he x y hε
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨N,hN⟩ := neighborhood_layer B τ hm hl (z := z) rfl ho hz
  let K (n : ℕ) := centralizerBall ((τ '' (B : Set A)) ∪ D n)
  have hk (n : ℕ) : IsClosed (K n) := centralizerBall_closed _
  have hdec : Antitone K := by
    intro m n hmn k hkn a ha
    exact hkn a ((union_subset_union (Subset.refl _) (hm hmn)) ha)
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  have hsmall (k : weakBall H) (h : k ∈ ⋂ n, K n) : ‖matrixTest e x y (ballOp k)‖ < ε :=
    hs _ (ballOp_le k)
      (fun b hB => (mem_iInter.mp h 0) _ (Or.inl ⟨b,hB,rfl⟩))
      (fun n d hd => (mem_iInter.mp h n) _ (Or.inr hd))
  obtain ⟨M,hM⟩ := eventually_small_on_nested K hdec (hk 0).isCompact hk
    _ (matrixTest_continuous e x y) ε hsmall
  let n := max N M
  obtain ⟨Q,hq,hfull,ht⟩ := approx_full B τ hshift (hp.part n)
    (fun i => hc _ _ (hp.mem n i))
  have huv := stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n) (hN n (le_max_left _ _))
  have hst := stable_small B τ (hp.part n) hq ht (hp.span n) (hM n (le_max_right _ _))
  obtain ⟨k,hu,hk⟩ := (huv.and hst).exists
  obtain ⟨w,hw,hc'⟩ := centralBlock_of_supply B τ hsup (hfull k)
  refine ⟨w,hu w hw,?_⟩
  intro T hT ht'
  exact hk T hT (fun b hb => by rw [← extRep_fix B τ w b hb]; exact ht' b) (hc' T ht')

theorem contradiction_of_shift (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hshift : ShiftModel τ) (hsup : DisjointSupply B τ) (hf : AbelianFlat τ)
    {e : H} (he : ‖e‖ = 1) : False := by
  let _ : BaireSpace (Xset B τ) := Xset_baire B τ
  let _ : Nonempty (Xset B τ) := Xset_nonempty B τ
  obtain ⟨z,hz⟩ := scalar_point (extRep B τ) e (extRep_cont B τ)
    (dense_of_shift B τ hsep hshift hsup hf he)
  have hn := nonscalar_of_multiplicity B τ τ (fun _ _ => rfl) (model_shifts B τ hshift).1 he
  exact hn (scalar_transfer B τ z (irreducible_restriction (extRep B τ z) B hsep hz))

end PureSW
end