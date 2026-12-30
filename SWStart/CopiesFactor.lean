import SWStart.CopiesDisjoint

/-! Amplification preserves factoriality of the restriction. -/
noncomputable section
open Set
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def blockUnit (i : ℕ) : Copies H →L[ℂ] Copies H :=
  (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.comp
    (slot 0 : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint

theorem block_apply (i : ℕ) (x : Copies H) : blockUnit i x = slot i (x 0) := by
  change slot i ((slot 0 : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint x) = _
  rw [slot_adjoint]

theorem block_commute (i : ℕ) (T : H →L[ℂ] H) : Commute (blockUnit i) (repeatOp T) := by
  apply ContinuousLinearMap.ext
  intro x
  change blockUnit i (repeatOp T x) = repeatOp T (blockUnit i x)
  rw [block_apply,block_apply,repeat_slot,repeat_apply]

theorem copies_factor (B : StarSubalgebra ℂ A) {σ : Rep A H} (hf : FactorImage (B.map σ)) :
    FactorImage (B.map (copiesRep σ)) := by
  intro T ht hd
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
  have hc : ∀ a ∈ B.map σ, Commute S a := by
    rintro _ ⟨b,hb,rfl⟩
    exact hcomp _ (ht _ ⟨b,hb,rfl⟩)
  have hdc : DoubleCommutes (B.map σ) S := by
    intro Z hz
    apply Commute.symm
    apply hcomp
    apply Commute.symm
    apply hd
    rintro _ ⟨b,hb,rfl⟩
    exact (hz _ ⟨b,hb,rfl⟩).map (copiesRep (StarAlgHom.id ℂ (H →L[ℂ] H)))
  obtain ⟨c,hc'⟩ := hf S hc hdc
  refine ⟨c,copies_ext ?_⟩
  intro i x
  rw [hs,hc',smul_apply,one_apply_eq_self,map_smul,smul_apply,one_apply_eq_self]

end PureSW
end