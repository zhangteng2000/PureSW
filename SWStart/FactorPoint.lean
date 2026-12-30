import SWStart.CutMultiplicity
import SWStart.NormOrbit

/-! If the extension space after countable amplification has a common point of norm continuity, every extension on the original space is a factor representation. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

theorem cut_extension (B : StarSubalgebra ℂ A) {σ π : Rep A H}
    (he : ExtendsOn B σ π) {v : Copies H →L[ℂ] Copies H}
    (hv : star v*v = 1) (hc : ∀ a, Commute (v*star v) (copiesRep π a))
    (hb : ∀ a ∈ B.map σ, Commute v (repeatOp a)) :
    ExtendsOn B (copiesRep σ) (cutRep (copiesRep π) v hv hc) := by
  intro b h
  change star v*repeatOp (π b)*v = repeatOp (σ b)
  have hh : Commute v (repeatOp (σ b)) := hb _ ⟨b,h,rfl⟩
  rw [he b h,mul_assoc,← hh.eq,← mul_assoc,hv,one_mul]

set_option maxHeartbeats 650000 in
theorem factor_at_norm_point [SeparableSpace A] [SeparableSpace H]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {σ : Rep A H} (hf : FactorImage (B.map σ)) {x : H} (hx : ‖x‖ = 1)
    (hpt : NormPoint B (copiesRep σ)) {π : Rep A H} (he : ExtendsOn B σ π) :
    FactorImage ((⊤ : StarSubalgebra ℂ A).map π) := by
  let _ : SeparableSpace (Copies H) := copies_separable
  apply factor_of_projections _ hx
  intro p hs hi hc hd
  by_cases hp : p = 0
  · exact Or.inl hp
  right
  by_contra hne
  let q := 1-p
  have hq : q ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have hqs : star q = q := by unfold q; rw [star_sub,star_one,hs]
  have hqi : q*q = q := by unfold q; rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]
  have hpc : CenterOf π p := by
    refine ⟨fun a => hc _ ⟨a,by simp,rfl⟩,?_⟩
    intro T ht
    apply Commute.symm
    apply hd
    rintro _ ⟨a,_,rfl⟩
    exact ht a
  have hqc : CenterOf π q :=
    ⟨fun a => (Commute.one_left _).sub_left (hpc.1 a),
      fun T ht => (Commute.one_left _).sub_left (hpc.2 T ht)⟩
  have hr {r : H →L[ℂ] H} (h : CenterOf π r) : ∀ a ∈ B.map σ, Commute r a := by
    rintro _ ⟨b,hb,rfl⟩
    change Commute r (σ b)
    rw [← he b hb]
    exact h.1 b
  obtain ⟨u,hu,hu',huc⟩ := copies_full hf (hr hpc) hs hi hp
  obtain ⟨v,hv,hv',hvc⟩ := copies_full hf (hr hqc) hqs hqi hq
  have hup : CenterOf (copiesRep π) (u*star u) := by rw [hu']; exact repeat_center hpc
  have hvq : CenterOf (copiesRep π) (v*star v) := by rw [hv']; exact repeat_center hqc
  have ho : u*star u*(v*star v) = 0 := by
    rw [hu',hv']
    change diagonalEmbed H p * diagonalEmbed H q = 0
    rw [← map_mul,show p*q = 0 by unfold q; rw [mul_sub,mul_one,hi,sub_self],map_zero]
  have hx' : ‖slot 0 x‖ = 1 := ((slot 0).norm_map x).trans hx
  exact no_disjoint_at_point B (copiesRep σ) hsep (copies_shift_model σ) hpt hx'
    (cut_extension B he hu hup.1 huc) (cut_extension B he hv hvq.1 hvc)
    (cut_multiplicity hu hu' hup.1) (cut_multiplicity hv hv' hvq.1) (cuts_disjoint hu hv hup hvq ho)

end PureSW
end