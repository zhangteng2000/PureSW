import SWStart.FactorRepresentation

/-! Extend diagonal uniqueness from the weak operator compactification to arbitrary linear contractions.
    In particular, a unital contractive extension into the smaller bicommutant rules out proper inclusion. -/
noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contract_eval (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (a : A) (x : H) :
    ‖F a x‖ ≤ ‖a‖ * ‖x‖ :=
  ((F a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((F.le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg _) hF)) (norm_nonneg _))

def contractForm (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (x : H) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟪x,F a x⟫_ℂ
      map_add' := by intro a b; rw [map_add,add_apply,inner_add_right]
      map_smul' := by intro r a; rw [map_smul,smul_apply,inner_smul_right]; rfl } (‖x‖^2)
    (fun a => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (contract_eval F hF a x) (norm_nonneg _)).trans
        (by apply le_of_eq; ring)))

theorem contract_state (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (h1 : F 1 = 1) {x : H} (hx : x ≠ 0) :
    (‖x‖^2)⁻¹ • contractForm F hF x ∈ states A := by
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  apply state_of_contracting_unital
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    intro a
    change ‖⟪x,F a x⟫_ℂ‖ ≤ _
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (contract_eval F hF a x) (norm_nonneg _)).trans
        (by apply le_of_eq; ring))
  · rw [smul_apply]
    change (‖x‖^2)⁻¹ • ⟪x,F 1 x⟫_ℂ = 1
    rw [h1,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
    change (‖x‖^2)⁻¹ • ((‖x‖ : ℂ)^2) = 1
    rw [Complex.real_smul,← Complex.ofReal_pow,← Complex.ofReal_mul,
      inv_mul_cancel₀ hp.ne',Complex.ofReal_one]

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)
variable [SeparableSpace A] [IsClosed (B : Set A)]

theorem weighted_map (hsep : SeparatesOn (B : Set A) (pureStates A))
    (π : Rep A H) (he : ExtendsOn B ρ π) (F : A →L[ℂ] (H →L[ℂ] H))
    (hF : ‖F‖ ≤ 1) (hfix : ∀ b ∈ B, F b = ρ b)
    (a : A) {ε : ℝ} (hε : 0 < ε) (K : ℕ → Finset (A × ℂ)) :
    ∃ s : Finset ℕ, ∀ (x : H) (q : ℕ → A × ℂ), (∀ n ∈ s, q n ∈ K n) →
      ‖⟪x,π a x⟫_ℂ - ⟪x,F a x⟫_ℂ‖ ≤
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
  let g := w⁻¹ • contractForm F hF x
  have hf : f ∈ states A := vector_state π hx
  have hg : g ∈ states A := contract_state F hF ((hfix 1 B.one_mem).trans (map_one ρ)) hx
  have hfg (b : A) (hb : b ∈ B) : f b = g b := by
    change w⁻¹ • ⟪x,π b x⟫_ℂ = w⁻¹ • ⟪x,F b x⟫_ℂ
    rw [he b hb,hfix b hb]
  have heq (b : A) : w • f b = vectorFunctional π x b := smul_inv_smul₀ hw.ne' _
  have hdiff : ‖⟪x,π a x⟫_ℂ - ⟪x,F a x⟫_ℂ‖ = w * ‖f a - g a‖ := by
    have hg' : w • g a = ⟪x,F a x⟫_ℂ := smul_inv_smul₀ hw.ne' _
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

variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H} {π : Rep A H}

set_option maxHeartbeats 750000 in
theorem resolved_maps (hsep : SeparatesOn (B : Set A) (pureStates A))
    (he : ExtendsOn B ρ π) (hp : ∀ n, Partition (P n))
    (hc : ∀ n i a, Commute (P n i) (π a)) (hr : Resolves π P)
    (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (hfix : ∀ b ∈ B, F b = ρ b)
    (hd : ∀ n i a, Commute (P n i) (F a))
    (a : A) (x : H) : ⟪x,π a x⟫_ℂ = ⟪x,F a x⟫_ℂ := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply small_of_each_budget (c := ‖x‖^2 + 2 * ‖a‖ * 2) (norm_nonneg _)
  intro ε hε
  let d (k : ℕ) := ε * (1/(2:ℝ))^k / weightAt k
  have hd' (k : ℕ) : 0 < d k := div_pos (by positivity) (weight_pos k)
  choose K hK using fun k => hr x (denseSeq A (Nat.unpair k).1) _ (hd' k)
  obtain ⟨s,hs⟩ := weighted_map B ρ hsep π he F hF hfix a hε K
  obtain ⟨n,hn⟩ := ((eventually_all_finset s).mpr (fun k _ => hK k)).exists
  choose! q hq hsum using hn
  let E (i : Fin (m n)) (k : ℕ) :=
    (vectorFunctional π (P n i x) (probeAt k (q k i))).re * weightAt k
  have htotal : ∑ i, ∑ k ∈ s, E i k ≤ ε * 2 := by
    rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (budget_sum s) hε.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [E,← Finset.sum_mul]
    exact (le_div_iff₀ (weight_pos k)).mp (hsum k hk)
  rw [← partition_form (hp n) _ (fun i => hc n i a),
      ← partition_form (hp n) _ (fun i => hd n i a),← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    hs (P n i x) (fun k => q k i) (fun k hk => hq k hk i)))
  change (∑ i, (ε * ‖P n i x‖^2 + 2 * ‖a‖ * ∑ k ∈ s, E i k)) ≤ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,partition_energy (hp n),← Finset.mul_sum]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left htotal (by positivity))
    (ε * ‖x‖^2)).trans (by apply le_of_eq; ring)

theorem contract_diagonal (hsep : SeparatesOn (B : Set A) (pureStates A))
    {D : ℕ → Set (H →L[ℂ] H)} (hm : Monotone D) (h : Levels D P)
    (hc : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (ρ a)) (hmax : Determining ρ D)
    (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (hfix : ∀ b ∈ B, F b = ρ b)
    (hD : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (F a)) (a : A) : F a = ρ a := by
  have hpc : ∀ n i a, Commute (P n i) (ρ a) := fun n i => hc n _ (h.mem n i)
  have hr := resolution_of_maximal (refining_of_levels h hm) hpc hmax h.span
  have hh := resolved_maps B ρ hsep (π := ρ) (fun _ _ => rfl) h.part hpc hr F hF hfix
    (fun n i => hD _ _ (h.mem n i)) a
  have ht : (F a).toLinearMap = (ρ a).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪F a x,x⟫_ℂ = ⟪ρ a x,x⟫_ℂ
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hh x).symm
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun ht x

/-- Lemma 2.3 for concrete representations. We assume only that the map is a linear contraction agreeing on B. -/
theorem retract_rigidity [SeparableSpace H]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (F : A →L[ℂ] (H →L[ℂ] H)) (hF : ‖F‖ ≤ 1) (hfix : ∀ b ∈ B, F b = ρ b)
    (hr : ∀ a, DoubleCommutes (B.map ρ) (F a)) : ¬ ProperRestriction B ρ := by
  obtain ⟨D,hm,hc,_,hmax,m,P,h⟩ := spectral_diagonal ρ
  have hd (n) (d) (h' : d ∈ D n) (a) : Commute d (F a) := by
    apply hr a
    rintro _ ⟨b,_,rfl⟩
    exact hc n d h' b
  rintro ⟨a,ha⟩
  apply ha
  rw [← contract_diagonal B ρ hsep hm h hc hmax F hF hfix hd a]
  exact hr a

end PureSW
end