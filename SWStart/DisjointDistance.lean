import SWStart.Separator
import SWStart.EscapingCut

/-! Central blocks and simultaneous approximation on two vectors give a uniform lower bound on the distance between disjoint vector states. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

theorem gap_at_projection (π : Rep A H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {p : H →L[ℂ] H} (hp : star p = p) (hd : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map π) p)
    (hpx : p x = x) (hpy : p y = 0) :
    ∃ c : A, ‖c‖ ≤ 1 ∧ 1/4 ≤ ‖⟪x,π c x⟫_ℂ - ⟪y,π c y⟫_ℂ‖ := by
  have h4 : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map π) ((4:ℂ) • p) := by
    intro t ht
    show t * ((4:ℂ) • p) = ((4:ℂ) • p) * t
    rw [mul_smul_comm,smul_mul_assoc,(hd _ ht).eq]
  obtain ⟨_,⟨z,_,rfl⟩,hh⟩ := mixed_approx h4 x y (show (0:ℝ) < 1/16 by norm_num)
  rw [star_smul,hp,smul_apply,smul_apply,hpx,hpy,smul_zero,sub_zero,
    show star (4:ℂ) = 4 by norm_num] at hh
  change ‖star (π z) x - (4:ℂ) • x‖^2 + ‖π z y‖^2 < 1/16 at hh
  apply vector_gap π hx hy (z := z)
  · nlinarith [sq_nonneg ‖π z y‖]
  · nlinarith [sq_nonneg ‖star (π z) x - (4:ℂ) • x‖]

theorem disjoint_distance {π ρ : Rep A H} (h : NoIntertwiner π ρ)
    {v : Fin 2 → H →L[ℂ] H} (hv : IsoPartition v)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1/4 ≤ dist (vectorFunctional π x) (vectorFunctional ρ y) := by
  let f := fun i : Fin 2 => if i = 0 then π else ρ
  let σ := sumRep hv f
  let p := v 0*star (v 0)
  have hf (i j : Fin 2) (hij : i ≠ j) : NoIntertwiner (f i) (f j) := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h' => hij (hi.trans h'.symm)
      simpa only [f,ite_eq_left hi,ite_eq_right hj] using h
    · have hj : j = 0 := by omega
      simpa only [f,ite_eq_right hi,ite_eq_left hj] using disjoint_symm h
  have hd : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map σ) p := by
    intro T ht
    exact central_range_projection hv f hf (fun a => ht _ ⟨a,by simp,rfl⟩) 0
  have hp : star p = p := by unfold p; rw [star_mul,star_star]
  have hpx : p (v 0 x) = v 0 x :=
    DFunLike.congr_fun (show p*v 0 = v 0 by unfold p; rw [mul_assoc,hv.iso,mul_one]) x
  have hpy : p (v 1 y) = 0 :=
    DFunLike.congr_fun (show p*v 1 = 0 by unfold p; rw [mul_assoc,hv.orth 0 1 (by decide),mul_zero]) y
  obtain ⟨c,hc,hg⟩ := gap_at_projection σ ((iso_norm_apply (hv.iso _) _).trans hx)
    ((iso_norm_apply (hv.iso _) _).trans hy) hp hd hpx hpy
  have he (i : Fin 2) (a : H) : ⟪v i a,σ c (v i a)⟫_ℂ = ⟪a,f i c a⟫_ℂ := by
    have hi : σ c * v i = v i * f i c := diagonalSum_right hv (fun i => f i c) i
    have hj : σ c (v i a) = v i (f i c a) := DFunLike.congr_fun hi a
    rw [hj,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp,hv.iso,one_apply_eq_self]
  rw [he,he,show f 0 = π by simp [f],show f 1 = ρ by simp [f]] at hg
  rw [dist_eq_norm]
  exact hg.trans (((vectorFunctional π x-vectorFunctional ρ y).le_opNorm c).trans
    (mul_le_of_le_one_right (norm_nonneg _) hc))

end PureSW
end