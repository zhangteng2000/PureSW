import SWStart.CenterFlat

/-! A uniform lower bound on the norm distance between unit vector states of two disjoint representations. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

theorem resolvent_cut (z : A) :
    ∃ c : A, ‖c‖ ≤ 1 ∧ ‖c * star z‖ ≤ 1 ∧ 1-c = c * star z * z := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  have h : IsStrictlyPositive (1 + star z*z) :=
    IsStrictlyPositive.add_nonneg (by cfc_tac) (star_mul_self_nonneg z)
  obtain ⟨u,hu⟩ := h.isUnit
  let c := (↑u⁻¹ : A)
  have hright : (1+star z*z)*c = 1 := by rw [← hu]; exact u.mul_inv
  have hleft : c*(1+star z*z) = 1 := by rw [← hu]; exact u.inv_mul
  have hc : star c = c := by
    have he := congrArg star hright
    rw [star_mul,star_add,star_one,star_mul,star_star] at he
    calc
      star c = star c*((1+star z*z)*c) := by rw [hright,mul_one]
      _ = c := by rw [← mul_assoc,he,one_mul]
  have he : star c*c + star (z*c)*(z*c) = c := by
    calc
      _ = c*(1+star z*z)*c := by rw [hc,star_mul,hc,mul_add,mul_one,add_mul]; simp only [mul_assoc]
      _ = c := by rw [hleft,one_mul]
  have h1 := star_mul_self_nonneg c
  have h2 := star_mul_self_nonneg (z*c)
  have hc1 : ‖c‖ ≤ 1 := by
    have hle : star c*c ≤ c := (le_add_of_nonneg_right h2).trans_eq he
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h1
    rw [CStarRing.norm_star_mul_self] at hnorm
    nlinarith [norm_nonneg c]
  have hc2 : ‖z*c‖ ≤ 1 := by
    have hle : star (z*c)*(z*c) ≤ c := (le_add_of_nonneg_left h1).trans_eq he
    have hnorm := (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h2).trans hc1
    rw [CStarRing.norm_star_mul_self] at hnorm
    nlinarith [norm_nonneg (z*c)]
  refine ⟨c,hc1,?_,?_⟩
  · have hh := norm_star (z*c)
    rw [star_mul,hc] at hh
    exact hh.trans_le hc2
  · rw [mul_add,mul_one,← mul_assoc] at hleft
    exact sub_eq_iff_eq_add'.mpr hleft.symm

theorem vector_gap (π : Rep A H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {z : A} (hz : ‖star (π z) x - (4:ℂ) • x‖ < 1/4) (hz' : ‖π z y‖ < 1/4) :
    ∃ c : A, ‖c‖ ≤ 1 ∧ 1/4 ≤ ‖⟪x,π c x⟫_ℂ - ⟪y,π c y⟫_ℂ‖ := by
  obtain ⟨c,hc,hc',he⟩ := resolvent_cut z
  have hcon (a : A) (ha : ‖a‖ ≤ 1) (v : H) : ‖π a v‖ ≤ ‖v‖ :=
    ((π a).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le π a).trans ha))
  have hxc : ‖π c x‖ ≤ 5/16 := by
    have hb := (hcon c hc _).trans_lt hz
    rw [map_sub,map_smul] at hb
    have ha := hcon _ hc' x
    rw [map_mul,map_star,mul_apply_eq_comp,hx] at ha
    have hh := norm_le_norm_sub_add ((4:ℂ) • π c x) (π c (star (π z) x))
    rw [norm_sub_rev,norm_smul,show ‖(4:ℂ)‖ = 4 by norm_num] at hh
    linarith
  have hyc : ‖y - π c y‖ < 1/4 := by
    have hh := (hcon _ hc' _).trans_lt hz'
    rw [← mul_apply_eq_comp,← map_mul,← he,map_sub,map_one,sub_apply,one_apply_eq_self] at hh
    exact hh
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x (π c x)
  rw [hx,one_mul] at h1
  have h2 := norm_inner_le_norm (𝕜 := ℂ) y (y - π c y)
  have hyy : ⟪y,y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hy]; simp
  rw [hy,one_mul,inner_sub_right,hyy] at h2
  have h3 := norm_le_norm_sub_add (1:ℂ) ⟪y,π c y⟫_ℂ
  rw [norm_one] at h3
  have h4 := norm_le_norm_sub_add ⟪y,π c y⟫_ℂ ⟪x,π c x⟫_ℂ
  rw [norm_sub_rev] at h4
  exact ⟨c,hc,by linarith⟩

end PureSW
end