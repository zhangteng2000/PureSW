import SWStart.Half

/-! If C is the commutant of an adjoint-closed family of operators, commuting with all projections in C
    implies commuting with every operator in C. -/
noncomputable section
open Set Filter
open scoped InnerProductSpace Topology ComplexStarModule
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem commute_of_projections (S : Set (H →L[ℂ] H)) (hs : ∀ a ∈ S, star a ∈ S)
    {Z : H →L[ℂ] H} (hz : ∀ p : H →L[ℂ] H, star p = p → p*p = p →
      (∀ a ∈ S, Commute p a) → Commute Z p)
    (T : H →L[ℂ] H) (ht : ∀ a ∈ S, Commute T a) : Commute Z T := by
  have estimate (n : ℕ) (x : H →L[ℂ] H) (hx : IsSelfAdjoint x)
      (hc : ∀ a ∈ S, Commute x a) :
      ‖Z*x-x*Z‖ ≤ 2*‖Z‖*‖x‖ * (1/(2:ℝ))^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,mul_one]
      apply (norm_sub_le _ _).trans
      exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans (by apply le_of_eq; ring)
    | succ n ih =>
      obtain ⟨p,hp,hi,hpc,hn⟩ := halve_selfadjoint hx
      have hpm (a : H →L[ℂ] H) (ha : a ∈ S) := hpc a (hc a ha) (hc _ (hs a ha))
      have hzp := hz p hp hi hpm
      let r := ‖x‖ / 2
      let y := r • (p+p-1)
      have hy : IsSelfAdjoint y := by
        show star (r • (p+p-1)) = r • (p+p-1)
        rw [star_smul,star_sub,star_add,hp,star_one,star_trivial]
      have comm (v : H →L[ℂ] H) (hv : Commute p v) : Commute y v := by
        have he := ((hv.add_left hv).sub_left (Commute.one_left v)).eq
        change (r • (p+p-1))*v = v*(r • (p+p-1))
        rw [smul_mul_assoc,mul_smul_comm,he]
      have h := ih (x-y) (hx.sub hy)
        (fun a ha => (hc a ha).sub_left (comm _ (hpm _ ha)))
      have he : Z*(x-y)-(x-y)*Z = Z*x-x*Z := by
        rw [mul_sub,sub_mul,(comm _ hzp.symm).eq]
        abel
      rw [he] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
        (by positivity : 0 ≤ 2 * ‖Z‖)) (by positivity : 0 ≤ (1/(2:ℝ))^n)).trans (by
          rw [pow_succ]; apply le_of_eq; ring))
  let C := StarSubalgebra.centralizer ℂ S
  have hTC : T ∈ C := (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    (fun a ha => ⟨(ht _ ha).eq.symm,(ht _ (hs _ ha)).eq.symm⟩)
  have hpart (u : selfAdjoint C) : Commute Z (u.val : H →L[ℂ] H) := by
    let x : H →L[ℂ] H := u.val.val
    have hx : IsSelfAdjoint x := congrArg (fun a : C => a.val) u.property.star_eq
    have hc (a) (ha : a ∈ S) : Commute x a :=
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp u.val.property _ ha).1.symm
    have hz0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (2*‖Z‖*‖x‖)
    rw [mul_zero] at hz0
    have hle := ge_of_tendsto hz0 (Eventually.of_forall fun n => estimate n x hx hc)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let t : C := ⟨T,hTC⟩
  have he := congrArg (fun a : C => a.val) (realPart_add_I_smul_imaginaryPart t)
  change (ℜ t).val.val + Complex.I • (ℑ t).val.val = T at he
  rw [← he]
  apply (hpart (ℜ t)).add_right
  show Z * (Complex.I • (ℑ t).val.val) = (Complex.I • (ℑ t).val.val) * Z
  rw [smul_mul_assoc,mul_smul_comm,(hpart (ℑ t)).eq]

end PureSW
end