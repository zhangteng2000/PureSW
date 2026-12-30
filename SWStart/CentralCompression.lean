import SWStart.CopiesDisjoint

/-! Countable amplification preserves central projections. Isometric compression to two orthogonal central projections gives disjoint representations. -/
noncomputable section
open Set
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def CenterOf (π : Rep A H) (p : H →L[ℂ] H) : Prop :=
  (∀ a, Commute p (π a)) ∧ ∀ T : H →L[ℂ] H, (∀ a, Commute T (π a)) → Commute p T

theorem repeat_center {π : Rep A H} {p : H →L[ℂ] H} (hp : CenterOf π p) :
    CenterOf (copiesRep π) (repeatOp p) := by
  constructor
  · intro a
    apply copies_ext
    intro i x
    simp only [mul_apply_eq_comp,copies_slot,repeat_slot]
    exact congrArg (slot i) (DFunLike.congr_fun (hp.1 a).eq x)
  · intro T ht
    apply copies_ext
    intro j x
    apply lp.ext
    funext i
    let S := (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
      (T.comp (slot j).toContinuousLinearMap)
    have hs (v : H) : S v = T (slot j v) i := slot_adjoint i _
    have he : Commute p S := by
      apply hp.2 S
      intro a
      apply ContinuousLinearMap.ext
      intro v
      change S (π a v) = π a (S v)
      rw [hs,hs,← copies_slot]
      have heq : T (copiesRep π a (slot j v)) = copiesRep π a (T (slot j v)) :=
        DFunLike.congr_fun (ht a).eq (slot j v)
      rw [heq]
      rfl
    have heq : p (S x) = S (p x) := DFunLike.congr_fun he.eq x
    rw [hs,hs] at heq
    rw [mul_apply_eq_comp,mul_apply_eq_comp,repeat_slot]
    exact heq

variable {π : Rep A H} {u v : H →L[ℂ] H}

def cutRep (π : Rep A H) (v : H →L[ℂ] H) (hi : star v*v = 1)
    (hc : ∀ a, Commute (v*star v) (π a)) : Rep A H where
  toFun a := star v*π a*v
  map_zero' := by simp
  map_one' := by rw [map_one,mul_one,hi]
  map_add' := by intro a b; rw [map_add,mul_add,add_mul]
  map_mul' := by
    intro a b
    have h : v*star v*π b*v = π b*v := by
      rw [(hc b).eq,mul_assoc,mul_assoc v,hi,mul_one]
    rw [map_mul]
    simp only [mul_assoc] at h ⊢
    rw [h]
  commutes' := by
    intro c
    have h : π (algebraMap ℂ A c) = algebraMap ℂ (H →L[ℂ] H) c := π.commutes c
    rw [h,← Algebra.commutes,mul_assoc,hi,mul_one]
  map_star' := by
    intro a
    simp only [map_star,star_mul,star_star,mul_assoc]

theorem cut_right (hi : star v*v = 1) (hc : ∀ a, Commute (v*star v) (π a)) (a : A) :
    v*cutRep π v hi hc a = π a*v := by
  change v*(star v*π a*v) = _
  rw [← mul_assoc,← mul_assoc,(hc a).eq,mul_assoc,mul_assoc v,hi,mul_one]

theorem cut_left (hi : star v*v = 1) (hc : ∀ a, Commute (v*star v) (π a)) (a : A) :
    cutRep π v hi hc a*star v = star v*π a := by
  have h := congrArg star (cut_right hi hc (star a))
  rw [star_mul,star_mul,map_star,map_star,star_star,star_star] at h
  exact h

theorem cuts_disjoint (hu : star u*u = 1) (hv : star v*v = 1)
    (hp : CenterOf π (u*star u)) (hq : CenterOf π (v*star v))
    (ho : u*star u*(v*star v) = 0) :
    NoIntertwiner (cutRep π u hu hp.1) (cutRep π v hv hq.1) := by
  intro T ht
  have hc (a : A) : Commute (u*T*star v) (π a) := by
    show u*T*star v*π a = π a*(u*T*star v)
    rw [mul_assoc,← cut_left hv hq.1,← mul_assoc, mul_assoc u T,ht,
      ← mul_assoc,cut_right, mul_assoc,mul_assoc,mul_assoc u]
  have he := (hp.2 _ hc).eq
  have hz : star v*(u*star u) = 0 := by
    have hh := congrArg star ho
    rw [star_mul,star_mul,star_mul,star_star,star_star,star_zero] at hh
    have he' := congrArg (fun z => star v * z) hh
    change star v*(v*star v*(u*star u)) = star v*0 at he'
    rwa [← mul_assoc,← mul_assoc (star v),hv,one_mul,mul_zero] at he'
  rw [mul_assoc (u*T) (star v) (u*star u),hz,mul_zero,← mul_assoc,← mul_assoc,
    mul_assoc u (star u),hu,mul_one] at he
  have hh := congrArg (fun z => star u*z*v) he
  change star u*(u*T*star v)*v = star u*0*v at hh
  rwa [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hv,mul_one,mul_zero,zero_mul] at hh

end PureSW
end