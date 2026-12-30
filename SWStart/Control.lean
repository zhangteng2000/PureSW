import SWStart.RightBranch

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem sum_forms {m : ℕ} {v : Fin m → H →L[ℂ] H} (hv : IsoPartition v)
    (ρ : Fin m → Rep A H) (x : H) (a : A) :
    vectorFunctional (sumRep hv ρ) x a =
      ∑ i, vectorFunctional (ρ i) (star (v i) x) a := by
  change ⟪x,(∑ i, v i * ρ i a * star (v i)) x⟫_ℂ = _
  rw [sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,vector_at,adj_pair (star (v i)),star_star]

theorem small_mixtures [SeparableSpace H] [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {z : Xset B τ} {x : H} (hx : ‖x‖ = 1)
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (y : Fin d → H), (∑ i, ‖y i‖^2) = 1 ∧
      ∀ ρ : Fin d → Rep A H, (∀ i, ExtendsOn B τ (ρ i)) →
      ∀ a : A, ‖(∑ i, vectorFunctional (ρ i) (y i) a) -
         vectorFunctional (extRep B τ z) x a‖ ≤ δ * ‖a‖ := by
  obtain ⟨V,hsub,hv,hz⟩ := mem_nhds_iff.mp (hcont (ball_mem_nhds _ hδ))
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨D,hm,hc,_,hd,m,P,hp⟩ := spectral_diagonal (extRep B τ z)
  have he : ExtendsOn B τ (extRep B τ z) := extRep_fix B τ z
  have hl := unique_of_determining B τ hsep he hm hc hd hp
  obtain ⟨n,hn⟩ := neighborhood_layer B τ hm hl (z := z) rfl ho hz
  have hb (i : Fin (m n)) (b : A) (h : b ∈ B) : Commute (P n i) (τ b) := by
    rw [← he b h]
    exact hc _ _ (hp.mem n i) b
  obtain ⟨Q,hq,hfull,ht⟩ := approx_full B τ hshift (hp.part n) hb
  obtain ⟨k,hk⟩ := (stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n) (hn n le_rfl)).exists
  obtain ⟨d,v,hs,hv',hle⟩ := hfull k
  refine ⟨d,fun i => star (v i) x,?_,?_⟩
  · have h := partition_energy (range_partition hs) x
    simp only [mul_apply_eq_comp,iso_norm_apply (hs.iso _),hx,one_pow] at h
    exact h
  · intro ρ hρ a
    have he' : ExtendsOn B τ (sumRep hs ρ) := fun b hb =>
      sumRep_fixed hs _ _ _ (fun i => hρ i _ hb) (fun i => hv' i b hb)
    obtain ⟨w,hw⟩ := extRep_surjective B τ _ he'
    have hw' : w.val ∈ U := by
      apply hk
      intro t ht a
      rw [hw]
      exact (commute_span (s := cuts v) (by
        rintro _ ⟨i,rfl⟩
        exact (range_projection_commutes hs ρ i a).symm) _ (hle ht)).symm
    have h : dist (vectorFunctional (extRep B τ w) x) (vectorFunctional (extRep B τ z) x) < δ :=
      hsub (show w.val ∈ U from hw')
    rw [← sum_forms hs,← hw]
    exact (dual_dist_iff _ _ hδ).mp h.le a

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Combine positive operator tests with a norm bound independent of the number of tests. -/
theorem joint_test {m : ℕ} (a : Fin m → A) :
    ∃ d : A, ‖d‖ ≤ 2 ∧ d = (1-d)*(∑ i,star (a i)*a i) ∧
      d = star d*d + ∑ i, star (a i*(1-d))*(a i*(1-d)) ∧ ‖1-d‖ ≤ 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  let s := ∑ i,star (a i)*a i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have h : IsStrictlyPositive (1+s) :=
    IsStrictlyPositive.add_nonneg (by cfc_tac) hs
  obtain ⟨u,hu⟩ := h.isUnit
  let c := (↑u⁻¹ : A)
  have hright : (1+s)*c = 1 := by rw [← hu]; exact u.mul_inv
  have hleft : c*(1+s) = 1 := by rw [← hu]; exact u.inv_mul
  have hc : star c = c := by
    have he := congrArg star hright
    rw [star_mul,star_add,star_one,hs.isSelfAdjoint.star_eq] at he
    calc
      star c = star c*((1+s)*c) := by rw [hright,mul_one]
      _ = c := by rw [← mul_assoc,he,one_mul]
  have he : star c*c + ∑ i, star (a i*c)*(a i*c) = c := by
    calc
      _ = c*(1+s)*c := by
        rw [hc,mul_add,mul_one,add_mul,show s = ∑ i,star (a i)*a i from rfl,
          Finset.mul_sum,Finset.sum_mul]
        simp only [star_mul,hc,mul_assoc]
      _ = c := by rw [hleft,one_mul]
  have hn : ‖c‖ ≤ 1 := by
    have hle : star c*c ≤ c := (le_add_of_nonneg_right
      (Finset.sum_nonneg (s := Finset.univ) (fun i _ => star_mul_self_nonneg (a i*c)))).trans_eq he
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
    rw [CStarRing.norm_star_mul_self] at hnorm
    nlinarith [norm_nonneg c]
  refine ⟨1-c,?_,?_,?_,by rwa [sub_sub_cancel]⟩
  · nontriviality A
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  · rw [sub_sub_cancel]
    rw [mul_add,mul_one] at hleft
    exact sub_eq_iff_eq_add'.mpr hleft.symm
  · rw [sub_sub_cancel,star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,
      eq_sub_of_add_eq' he,hc]
    abel

theorem joint_form {m : ℕ} (ρ : Rep A H) (a : Fin m → A) (ha : ∀ i, ‖a i‖ ≤ 1)
    {d : A} (hd : d = star d*d + ∑ i, star (a i*(1-d))*(a i*(1-d))) (i : Fin m) (y : H) :
    ‖ρ (a i) y‖^2 ≤ 2 * (vectorFunctional ρ y d).re := by
  have hsq (b : A) : (vectorFunctional ρ y (star b*b)).re = ‖ρ b y‖^2 :=
    (cyclic_norm ρ y b).symm
  have he : (vectorFunctional ρ y d).re = ‖ρ d y‖^2 + ∑ j, ‖ρ (a j*(1-d)) y‖^2 := by
    conv => lhs; rw [hd,map_add,map_sum,Complex.add_re,Complex.re_sum]
    simp only [hsq]
  have hi := Finset.single_le_sum (f := fun j => ‖ρ (a j*(1-d)) y‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₁ : ‖ρ (a i) y‖ ≤ ‖ρ d y‖ + ‖ρ (a i*(1-d)) y‖ := by
    have hh : ρ (a i) y = ρ (a i) (ρ d y) + ρ (a i*(1-d)) y := by
      rw [← mul_apply_eq_comp,← map_mul,← add_apply,← map_add,← mul_add,add_sub_cancel,mul_one]
    rw [hh]
    apply (norm_add_le _ _).trans
    exact add_le_add (((ρ (a i)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (ha i)))) le_rfl
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
  nlinarith only [hi,sq_nonneg (‖ρ d y‖-‖ρ (a i*(1-d)) y‖)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ}

theorem joint_upper (π : Rep A H) (a : Fin m → A) (ha : ∀ i, ‖a i‖ ≤ 1)
    {d : A} (hd : d = (1-d)*(∑ i,star (a i)*a i)) (hn : ‖1-d‖ ≤ 1)
    {x : H} (hx : ‖x‖ = 1) :
    (vectorFunctional π x d).re ≤ ∑ i, ‖π (a i) x‖ := by
  rw [vector_at]
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  rw [hx,one_mul]
  have hcon (b : A) (h : ‖b‖ ≤ 1) (y) : ‖π b y‖ ≤ ‖y‖ :=
    ((π b).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le _ _).trans h))
  rw [hd,map_mul,mul_apply_eq_comp]
  apply (hcon _ hn _).trans
  rw [map_sum,sum_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul,mul_apply_eq_comp]
  exact hcon _ (by rw [norm_star]; exact ha i) _

theorem joint_bound {x : H} (hx : ‖x‖ = 1) (y : Fin m → H) (π : Rep A H)
    (ρ : Fin m → Rep A H) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ a : A, ‖(∑ i, vectorFunctional (ρ i) (y i) a) -
         vectorFunctional π x a‖ ≤ δ * ‖a‖)
    (a : Fin m → A) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∑ i, ‖ρ i (a i) (y i)‖^2 ≤ 2 * (∑ i, ‖π (a i) x‖) + 4*δ := by
  obtain ⟨d,hd,he,hf,hn⟩ := joint_test a
  have h := (Complex.re_le_norm _).trans ((hp d).trans (mul_le_mul_of_nonneg_left hd hδ.le))
  rw [Complex.sub_re,Complex.re_sum] at h
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => joint_form (ρ i) a ha hf i (y i))
  rw [← Finset.mul_sum] at h'
  linarith only [h,h',joint_upper π a ha he hn hx]

/-- At a common point of norm continuity, for any tolerance some unit vector gives control of all extensions. -/
theorem controlled_vector [SeparableSpace H] [SeparableSpace A]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {z : Xset B τ} {x : H} (hx : ‖x‖ = 1)
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : H, ‖y‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : Rep A H, ExtendsOn B τ ρ →
      ∀ a : A, ‖a‖ ≤ 1 → ‖extRep B τ z a x‖ < δ → ‖ρ a y‖^2 < ε := by
  obtain ⟨d,y,hy,hp⟩ := small_mixtures B τ hsep hshift hx hcont (show 0 < ε/16 by positivity)
  by_contra! h
  have h₁ (i) : ∃ ρ : Rep A H, ExtendsOn B τ ρ ∧ ∃ a : A, ‖a‖ ≤ 1 ∧
      ‖extRep B τ z a x‖ ≤ ε/8*‖y i‖^2 ∧ ε*‖y i‖^2 ≤ ‖ρ a (y i)‖^2 := by
    by_cases hz : y i = 0
    · exact ⟨τ,fun _ _ => rfl,0,by simp,by simp [hz],by simp [hz]⟩
    let c := (‖y i‖ : ℂ)⁻¹
    obtain ⟨ρ,he,a,ha,hn,hh⟩ := h (c • y i) (norm_smul_inv_norm (𝕜 := ℂ) hz)
      (ε/8 * ‖y i‖^2) (by have := norm_pos_iff.mpr hz;positivity)
    refine ⟨ρ,he,a,ha,hn.le,?_⟩
    rw [map_smul,norm_smul,mul_pow] at hh
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq
    unfold c
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_right_comm,
      ← mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_pow,one_mul]
  choose ρ he a ha hn hh using h₁
  have h₂ := joint_bound hx y (extRep B τ z) ρ (show 0 < ε/16 by positivity) (hp ρ he) a ha
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [← Finset.mul_sum,hy,mul_one] at hl hu
  linarith only [hε,h₂,hu,hl]

end PureSW
end