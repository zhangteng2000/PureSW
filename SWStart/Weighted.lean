import SWStart.ProbeCover

/-! A homogeneous version of the finite cover argument applies directly to unnormalized vector functionals. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

def limitFunctional (p : Envelope B ρ) (x : H) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟪x,observe B ρ p a x⟫_ℂ
      map_add' := by intro a b; rw [observe_add,add_apply,inner_add_right]
      map_smul' := by intro r a; rw [observe_smul,smul_apply,inner_smul_right]; rfl } (‖x‖^2)
    (fun a => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (observe_bound B ρ p a x) (norm_nonneg _)).trans
        (by apply le_of_eq; ring)))

theorem limit_state (p : Envelope B ρ) {x : H} (hx : x ≠ 0) :
    (‖x‖^2)⁻¹ • limitFunctional B ρ p x ∈ states A := by
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  apply state_of_contracting_unital
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    intro a
    change ‖⟪x,observe B ρ p a x⟫_ℂ‖ ≤ _
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (observe_bound B ρ p a x) (norm_nonneg _)).trans
        (by apply le_of_eq; ring))
  · rw [smul_apply]
    change (‖x‖^2)⁻¹ • ⟪x,observe B ρ p 1 x⟫_ℂ = 1
    rw [observe_restrict B ρ p 1 B.one_mem,map_one,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
    change (‖x‖^2)⁻¹ • ((‖x‖ : ℂ)^2) = 1
    rw [Complex.real_smul,← Complex.ofReal_pow,← Complex.ofReal_mul,
      inv_mul_cancel₀ hp.ne',Complex.ofReal_one]

variable [SeparableSpace A] [IsClosed (B : Set A)]

theorem weighted_control (hsep : SeparatesOn (B : Set A) (pureStates A))
    (π : Rep A H) (he : ExtendsOn B ρ π) (p : Envelope B ρ)
    (a : A) {ε : ℝ} (hε : 0 < ε) (K : ℕ → Finset (A × ℂ)) :
    ∃ s : Finset ℕ, ∀ (x : H) (q : ℕ → A × ℂ), (∀ n ∈ s, q n ∈ K n) →
      ‖⟪x,π a x⟫_ℂ - ⟪x,observe B ρ p a x⟫_ℂ‖ ≤
        ε * ‖x‖^2 + 2 * ‖a‖ * ∑ n ∈ s, (vectorFunctional π x (probeAt n (q n))).re * weightAt n := by
  obtain ⟨s,hs⟩ := finite_probe_cover B hsep a hε K
  refine ⟨s,fun x q hq => ?_⟩
  by_cases hx : x = 0
  · subst x
    have hz (b : A) : vectorFunctional π 0 b = 0 := by
      change ⟪(0:H),π b 0⟫_ℂ = 0
      simp
    simp [hz]
  let w := ‖x‖^2
  have hw : 0 < w := pow_pos (norm_pos_iff.mpr hx) _
  let f := w⁻¹ • vectorFunctional π x
  let g := w⁻¹ • limitFunctional B ρ p x
  have hf : f ∈ states A := vector_state π hx
  have hg : g ∈ states A := limit_state B ρ p hx
  have hfg (b : A) (hb : b ∈ B) : f b = g b := by
    change w⁻¹ • ⟪x,π b x⟫_ℂ = w⁻¹ • ⟪x,observe B ρ p b x⟫_ℂ
    rw [he b hb,observe_restrict B ρ p b hb]
  have heq (b : A) : w • f b = vectorFunctional π x b := smul_inv_smul₀ hw.ne' _
  have hdiff : ‖⟪x,π a x⟫_ℂ - ⟪x,observe B ρ p a x⟫_ℂ‖ = w * ‖f a - g a‖ := by
    have hg' : w • g a = ⟪x,observe B ρ p a x⟫_ℂ := smul_inv_smul₀ hw.ne' _
    rw [← Real.norm_of_nonneg hw.le,← norm_smul,smul_sub,heq,hg']
    rfl
  let v (n : ℕ) := (vectorFunctional π x (probeAt n (q n))).re * weightAt n
  have hv (n : ℕ) : v n = w * ((f (probeAt n (q n))).re * weightAt n) := by
    unfold v
    rw [← heq,Complex.smul_re,smul_eq_mul,mul_assoc]
  have hn (n : ℕ) (_ : n ∈ s) : 0 ≤ v n := by
    rw [hv]
    exact mul_nonneg hw.le (mul_nonneg (probe_bounds hf _ _ _).1 (weight_pos n).le)
  rw [hdiff]
  rcases lt_or_ge ‖f a - g a‖ ε with h|h
  · exact (mul_le_mul_of_nonneg_left h.le hw.le).trans ((mul_comm w ε).le.trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg hn))))
  obtain ⟨n,hns,hn'⟩ := hs f hf g hg hfg h
  have hs' : w ≤ ∑ i ∈ s, v i := by
    apply le_trans _ (Finset.single_le_sum hn hns)
    rw [hv]
    exact le_mul_of_one_le_right hw.le (hn' _ (hq n hns)).le
  have hh : ‖f a - g a‖ ≤ 2 * ‖a‖ := by
    have h1 := f.le_opNorm a
    have h2 := g.le_opNorm a
    rw [hf.1,one_mul] at h1
    rw [hg.1,one_mul] at h2
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [mul_comm w]
  exact (mul_le_mul hh hs' hw.le (by positivity)).trans
    (le_add_of_nonneg_left (mul_nonneg hε.le hw.le))

end PureSW
end