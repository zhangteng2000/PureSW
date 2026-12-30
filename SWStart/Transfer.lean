import SWStart.Diagonals

/-! In Section 4, diagonal uniqueness constrains the commutant, and a smallness estimate yields SmallDiagonal. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {A R : Type*} [CStarAlgebra A] [CStarAlgebra R]

def conjugateRep (π : A →⋆ₐ[ℂ] R) (u : R) (hu : u ∈ unitary R) : A →⋆ₐ[ℂ] R where
  toFun a := u * π a * star u
  map_zero' := by simp
  map_one' := by rw [map_one,mul_one,hu.2]
  map_add' := by intro a b; rw [map_add,mul_add,add_mul]
  map_mul' := by
    intro a b
    rw [map_mul]
    have h (z : R) : star u * (u * z) = z := by rw [← mul_assoc,hu.1,one_mul]
    simp only [mul_assoc,h]
  commutes' := by
    intro c
    have h : π (algebraMap ℂ A c) = algebraMap ℂ R c := π.commutes c
    rw [h,← Algebra.commutes,mul_assoc,hu.2,mul_one]
  map_star' := by intro a; rw [star_mul,star_star,star_mul,map_star,mul_assoc]

theorem conjugate_fixed (π : A →⋆ₐ[ℂ] R) {u : R} (hu : u ∈ unitary R)
    {a : A} (hc : Commute u (π a)) : conjugateRep π u hu a = π a := by
  change u * π a * star u = π a
  rw [hc.eq,mul_assoc,hu.2,mul_one]

theorem conjugate_commute {u d x : R} (hu : u ∈ unitary R) (hc : Commute u d)
    (hx : Commute d x) : Commute d (u*x*star u) := by
  have hstar : Commute d (star u) := by
    calc
      d * star u = (star u*u)*(d*star u) := by rw [hu.1,one_mul]
      _ = star u*d := by
        rw [mul_assoc,← mul_assoc u,hc.eq,mul_assoc d,hu.2,mul_one]
  exact (hc.symm.mul_right hx).mul_right hstar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ π : Rep A H)
variable {D : ℕ → Set (H →L[ℂ] H)}

theorem diagonal_centralizer (he : ExtendsOn B ρ π)
    (hd : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a))
    (hs : ∀ n, ∀ d ∈ D n, star d ∈ D n)
    (hu : UniqueOnDiagonal B ρ π D)
    (T : H →L[ℂ] H) (ht : ∀ b ∈ B, Commute T (ρ b))
    (hdt : ∀ n, ∀ d ∈ D n, Commute T d) : ∀ a, Commute T (π a) := by
  let S : Set (H →L[ℂ] H) := (ρ '' (B : Set A)) ∪ ⋃ n, D n
  let C := StarSubalgebra.centralizer ℂ S
  let _ : IsClosed (C : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  have hm : T ∈ C := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro z (⟨b,hb,rfl⟩|hz)
    · exact ⟨(ht b hb).eq.symm,by rw [← map_star]; exact (ht _ (star_mem hb)).eq.symm⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨(hdt n z hn).eq.symm,(hdt n _ (hs n z hn)).eq.symm⟩
  intro a
  refine commute_of_commute_unitaries C (π a) ?_ ⟨T,hm⟩
  intro U
  let u := U.val.val
  have hun : u ∈ unitary (H →L[ℂ] H) := unitary_in_ambient U
  have hcomm (z : H →L[ℂ] H) (hz : z ∈ S) : Commute u z :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp U.val.property z hz).1.symm
  let τ := conjugateRep π u hun
  have hfix : ExtendsOn B ρ τ := by
    intro b hb
    have h : Commute u (π b) := by
      rw [he b hb]
      exact hcomm _ (Or.inl ⟨b,hb,rfl⟩)
    exact (conjugate_fixed π hun h).trans (he b hb)
  obtain ⟨z,hz⟩ := extRep_surjective B ρ τ hfix
  have htau (b : A) : observe B ρ z.val b = τ b := by rw [← extRep_eq,hz]
  have hc (n : ℕ) (d : H →L[ℂ] H) (h : d ∈ D n) (b : A) :
      Commute d (observe B ρ z.val b) := by
    rw [htau]
    exact conjugate_commute hun (hcomm _ (Or.inr (mem_iUnion.mpr ⟨n,h⟩))) (hd n d h b)
  have hconj : u * π a * star u = π a := (htau a).symm.trans (hu z.val hc a)
  show u * π a = π a * u
  calc
    u * π a = u * π a * star u * u := by rw [mul_assoc, hun.1,mul_one]
    _ = _ := by rw [hconj]

theorem small_of_diagonal (he : ExtendsOn B ρ π) {e x y : H} {ε : ℝ}
    (hm : Monotone D) (hp : ∀ n, FullPartition B ρ (D n))
    (hd : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a))
    (hs : ∀ n, ∀ d ∈ D n, star d ∈ D n)
    (hu : UniqueOnDiagonal B ρ π D)
    (hflat : ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ a, Commute T (π a)) →
      (∀ n, ∀ d ∈ D n, Commute T d) → ‖matrixTest e x y T‖ < ε) :
    SmallDiagonal B ρ e x y ε π :=
  ⟨D,hm,hp,hu,fun T hT hcom ht => hflat T hT
    (diagonal_centralizer B ρ π he hd hs hu T hcom ht) ht⟩

end PureSW
end