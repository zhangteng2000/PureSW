import SWStart.FactorReduction

/-! A nonzero projection in a factor has central support one. Invariant subspaces give the required cancellation law. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p T : H →L[ℂ] H}

theorem full_support (hf : FactorImage C) (hp : DoubleCommutes C p) (hn : p ≠ 0)
    (ht : ∀ a ∈ C, T*a*p = 0) : T = 0 := by
  let X : Set H := {x | ∃ a ∈ C, ∃ v : H, x = a (p v)}
  let M := Submodule.span ℂ X
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let q := K.starProjection
  have inv (R : H →L[ℂ] H) (h : MapsTo R X X) : MapsTo R (K : Set H) K := by
    have hm : MapsTo R (M : Set H) M := by
      intro v hv
      change v ∈ Submodule.span ℂ X at hv
      induction hv using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span (h ha)
      | zero => rw [map_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
    exact hm.closure R.continuous
  have hc (R : H →L[ℂ] H) (h : MapsTo R X X) (hs : MapsTo (star R : H →L[ℂ] H) X X) :
      Commute q R := by
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (R x) = R (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv R h (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (inv (star R) hs hy)
  have hl (R : H →L[ℂ] H) (hr : R ∈ C) : MapsTo R X X := by
    rintro _ ⟨a,ha,v,rfl⟩
    exact ⟨R*a,C.mul_mem hr ha,v,rfl⟩
  have hr (R : H →L[ℂ] H) (h : ∀ a ∈ C, Commute R a) : MapsTo R X X := by
    rintro _ ⟨a,ha,v,rfl⟩
    exact ⟨a,ha,R v,DFunLike.congr_fun ((h a ha).mul_right (hp R h)).eq v⟩
  have hq : DoubleCommutes C q := by
    intro R h
    apply Commute.symm
    refine hc R (hr R h) (hr (star R) ?_)
    intro a ha
    have he := congrArg star (h _ (star_mem ha)).eq
    rw [star_mul,star_mul,star_star] at he
    exact he.symm
  obtain ⟨z,hz⟩ := hf q (fun R h => hc R (hl R h) (hl _ (star_mem h))) hq
  have hqp : q*p = p := by
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact M.le_topologicalClosure (Submodule.subset_span ⟨1,C.one_mem,x,rfl⟩)
  have hz' : z = 1 := by
    rw [hz,smul_mul_assoc,one_mul] at hqp
    exact (smul_left_injective ℂ hn) (hqp.trans (one_smul ℂ p).symm)
  rw [hz',one_smul] at hz
  have hzero : (K : Set H) ⊆ {x | T x = 0} := by
    have hm : M ≤ LinearMap.ker T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,v,rfl⟩
      exact DFunLike.congr_fun (ht a ha) v
    exact closure_minimal (show (M : Set H) ⊆ {x | T x = 0} from hm)
      (isClosed_eq T.continuous continuous_const)
  apply ContinuousLinearMap.ext
  intro x
  apply hzero
  apply Submodule.starProjection_eq_self_iff.mp
  change q x = x
  rw [hz,one_apply_eq_self]

theorem compression_separates (hf : FactorImage C) (hp : DoubleCommutes C p)
    (hs : star p = p) (hn : p ≠ 0) (ht : ∀ a ∈ C, ∀ b ∈ C, p*a*T*b*p = 0) : T = 0 := by
  apply full_support hf hp hn
  intro b hb
  apply star_injective
  rw [star_zero]
  apply full_support hf hp hn
  intro a ha
  have he := congrArg star (ht _ (star_mem ha) b hb)
  simpa only [star_mul,star_star,star_zero,hs,mul_assoc] using he

end PureSW
end