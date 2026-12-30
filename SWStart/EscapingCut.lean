import SWStart.CentralCompression

/-! The compressed representation admits no nonzero intertwiner from the original representation. -/
noncomputable section
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π ρ : Rep A H}

theorem disjoint_symm (h : NoIntertwiner π ρ) : NoIntertwiner ρ π := by
  intro T ht
  apply star_injective
  rw [star_zero]
  apply h
  intro a
  have he := congrArg star (ht (star a))
  rw [star_mul,star_mul,← map_star,← map_star,star_star] at he
  exact he.symm

theorem copies_kill {p : H →L[ℂ] H} (h : ∀ T : H →L[ℂ] H, (∀ a, T*ρ a = π a*T) → p*T = 0)
    (T : Copies H →L[ℂ] Copies H) (ht : ∀ a, T*copiesRep ρ a = copiesRep π a*T) :
    repeatOp p*T = 0 := by
  apply copies_ext
  intro j x
  apply lp.ext
  funext i
  let S := (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
    (T.comp (slot j).toContinuousLinearMap)
  have hs (v : H) : S v = T (slot j v) i := slot_adjoint i _
  have he : p*S = 0 := by
    apply h
    intro a
    apply ContinuousLinearMap.ext
    intro v
    change S (ρ a v) = π a (S v)
    rw [hs,hs,← copies_slot]
    have heq : T (copiesRep ρ a (slot j v)) = copiesRep π a (T (slot j v)) :=
      DFunLike.congr_fun (ht a) (slot j v)
    rw [heq]
    rfl
  change p (T (slot j x) i) = 0
  rw [← hs]
  exact DFunLike.congr_fun he x

theorem cuts_kill {u v : H →L[ℂ] H} (hu : star u*u = 1) (hv : star v*v = 1)
    (hp : ∀ a, Commute (u*star u) (π a)) (hq : ∀ a, Commute (v*star v) (ρ a))
    (ho : ∀ T : H →L[ℂ] H, (∀ a, T*ρ a = π a*T) → u*star u*T = 0) :
    NoIntertwiner (cutRep π u hu hp) (cutRep ρ v hv hq) := by
  intro T ht
  have hc (a : A) : u*T*star v*ρ a = π a*(u*T*star v) := by
    rw [mul_assoc,← cut_left hv hq,← mul_assoc,mul_assoc u T,ht,← mul_assoc,cut_right,
      mul_assoc,mul_assoc,mul_assoc u]
  have he := ho (u*T*star v) hc
  rw [← mul_assoc,← mul_assoc,mul_assoc u (star u),hu,mul_one] at he
  have hh := congrArg (fun z => star u*z*v) he
  change star u*(u*T*star v)*v = star u*0*v at hh
  rwa [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hv,mul_one,mul_zero,zero_mul] at hh

end PureSW
end