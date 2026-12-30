import SWStart.Polar

/-! A weighted sum of countably many detecting operators along isometries with orthogonal ranges gives an injection into the range of the prescribed projection. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p : H →L[ℂ] H}

theorem stack_injection {t v : ℕ → H →L[ℂ] H} (hi : ∀ i, star (v i)*v i = 1)
    (ho : ∀ i j, i ≠ j → star (v i)*v j = 0) (hr : ∀ i, p*(v i*t i) = v i*t i)
    (hc : ∀ i, ∀ a ∈ C, Commute (v i*t i) a)
    (ht : ∀ x, (∀ i, t i x = 0) → x = 0) :
    ∃ T : H →L[ℂ] H, Function.Injective T ∧ p*T = T ∧ ∀ a ∈ C, Commute T a := by
  let r (i : ℕ) := (1/2 : ℝ)^i / (‖v i*t i‖ + 1)
  let F (i : ℕ) := r i • (v i*t i)
  have hpos (i : ℕ) : 0 < r i := by unfold r; positivity
  have hsum : Summable F := by
    apply Summable.of_norm_bounded summable_geometric_two
    intro i
    rw [show F i = r i • (v i*t i) from rfl,norm_smul,Real.norm_of_nonneg (hpos i).le]
    unfold r
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < ‖v i*t i‖ + 1)).mpr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  let T := ∑' i, F i
  have he (i : ℕ) : star (v i)*T = r i • t i := by
    refine (hsum.hasSum.mul_left (star (v i))).tsum_eq.symm.trans ?_
    rw [tsum_eq_single i]
    · unfold F
      rw [mul_smul_comm,← mul_assoc,hi,one_mul]
    · intro j hj
      unfold F
      rw [mul_smul_comm,← mul_assoc,ho _ _ (Ne.symm hj),zero_mul,smul_zero]
  refine ⟨T,?_,?_,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply ht
    intro i
    have hz := DFunLike.congr_fun (he i).symm (x-y)
    change r i • t i (x-y) = star (v i) (T (x-y)) at hz
    rw [map_sub T,h,sub_self,map_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (hpos i).ne'
  · have hr' : ∀ i, p*F i = F i := fun i => by unfold F; rw [mul_smul_comm,hr]
    apply (hsum.hasSum.mul_left p).unique
    simpa only [hr'] using hsum.hasSum
  · intro a ha
    have hh (i : ℕ) : F i*a = a*F i := by
      unfold F
      rw [smul_mul_assoc,mul_smul_comm,(hc i a ha).eq]
    apply (hsum.hasSum.mul_right a).unique
    simpa only [hh] using hsum.hasSum.mul_left a

end PureSW
end