import SWStart.Stable

/-! Diagonal neighborhood control and coefficient estimates persist under pointwise strong approximation of the block projections. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)
    {m : ℕ} {P : Fin m → H →L[ℂ] H} {Q : ℕ → Fin m → H →L[ℂ] H}

theorem stable_neighborhood (hp : Partition P) (hq : ∀ n, Partition (Q n))
    (ht : ∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (P i x)))
    {U : Set (Envelope B ρ)} (hu : IsOpen U) {S : Set (H →L[ℂ] H)}
    (hs : S ⊆ (Submodule.span ℂ (range P) : Set (H →L[ℂ] H)))
    (hi : diagonalSlice B ρ S ⊆ U) :
    ∀ᶠ n in atTop, ∀ z : Xset B ρ, (∀ d ∈ range (Q n), ∀ a, Commute d (extRep B ρ z a)) →
      z.val ∈ U := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  have hf (a : A) : ∃ (c : ℂ) (g : Envelope B ρ → weakBall H), Continuous g ∧
      ∀ t, observe B ρ t a = c • ballOp (g t) :=
    ⟨_,fun t => t.val a,(continuous_apply a).comp continuous_subtype_val,fun _ => rfl⟩
  have hex : ∀ t ∈ Uᶜ, (∀ i a, Commute (P i) (observe B ρ t a)) → False := by
    intro t h hc
    apply h
    apply hi
    intro d hd a
    apply Commute.symm
    apply commute_span _ d (hs hd)
    rintro _ ⟨i,rfl⟩
    exact (hc i a).symm
  filter_upwards [stable_commuting (observe B ρ) hf Uᶜ hu.isClosed_compl.isCompact hp hq ht hex]
    with n hn
  intro z hz
  by_contra h
  apply hn _ h
  intro i a
  rw [← extRep_eq]
  exact hz _ (mem_range_self i) a

theorem stable_small {S : Set (H →L[ℂ] H)} {e x y : H} {ε : ℝ}
    (hp : Partition P) (hq : ∀ n, Partition (Q n))
    (ht : ∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (P i x)))
    (hs : S ⊆ (Submodule.span ℂ (range P) : Set (H →L[ℂ] H)))
    (hi : ∀ k ∈ centralizerBall ((ρ '' (B : Set A)) ∪ S), ‖matrixTest e x y (ballOp k)‖ < ε) :
    ∀ᶠ n in atTop, ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ b ∈ B, Commute T (ρ b)) →
      (∀ d ∈ range (Q n), Commute T d) → ‖matrixTest e x y T‖ < ε := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  let K := centralizerBall (ρ '' (B : Set A)) ∩
    {k : weakBall H | ε ≤ ‖matrixTest e x y (ballOp k)‖}
  have hk : IsCompact K := ((centralizerBall_closed _).inter
    (isClosed_le continuous_const (matrixTest_continuous e x y).norm)).isCompact
  have hex : ∀ t ∈ K, (∀ i (_ : Unit), Commute (P i) (ballOp t)) → False := by
    intro t hh hc
    apply not_lt_of_ge (show ε ≤ ‖matrixTest e x y (ballOp t)‖ from hh.2)
    apply hi
    rintro d (hd|hd)
    · exact hh.1 _ hd
    · apply commute_span _ d (hs hd)
      rintro _ ⟨i,rfl⟩
      exact (hc i ()).symm
  have hc := stable_commuting (fun k (_ : Unit) => ballOp k)
    (fun _ => ⟨1,id,continuous_id,fun t => (one_smul ℂ (ballOp t)).symm⟩) K hk hp hq ht hex
  filter_upwards [hc] with n hn
  intro T hT hb hd
  obtain ⟨t,rfl⟩ := ballOp_surj T hT
  apply lt_of_not_ge
  intro h
  refine hn t ⟨?_,h⟩ (fun i _ => (hd _ (mem_range_self i)).symm)
  rintro _ ⟨b,hb',rfl⟩
  exact hb b hb'

theorem neighborhood_layer {π : Rep A H} {D : ℕ → Set (H →L[ℂ] H)}
    (hm : Monotone D) (hl : UniqueOnDiagonal B ρ π D) {z : Xset B ρ} (he : extRep B ρ z = π)
    {U : Set (Envelope B ρ)} (hu : IsOpen U) (hz : z.val ∈ U) :
    ∃ N, ∀ n ≥ N, diagonalSlice B ρ (D n) ⊆ U := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  let K (n : ℕ) := diagonalSlice B ρ (D n)
  have hcl (n) : IsClosed (K n) := diagonalSlice_closed B ρ _
  have hdec : Antitone K := fun _ _ h _ hp d hd => hp d (hm h hd)
  have hi : (⋂ n, K n) ⊆ U := by
    intro p hp
    have h := hl p (mem_iInter.mp hp)
    have heq : p = z.val := by
      apply Subtype.ext
      apply fieldOp_injective
      funext a
      rw [← he] at h
      exact (h a).trans (extRep_eq B ρ z a)
    rwa [heq]
  obtain ⟨N,hN⟩ := nested_inside K hdec (hcl 0).isCompact hcl hu hi
  exact ⟨N,fun _ h => (hdec h).trans hN⟩

end PureSW
end