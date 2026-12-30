import SWStart.Vectors

/-! Vector state estimates, perturbations of extension fibers and the diameter argument in §3.
    The hypotheses below specify the inputs from standard form and homogeneity. -/
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace PureSW
section Vectors
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem vector_perturbation (Φ : E → H →L[ℂ] H) (hΦ : ∀ a, ‖Φ a‖ ≤ ‖a‖)
    (v w : H) (f g : E →L[ℂ] ℂ) (hf : ∀ x, f x = ⟪v,Φ x v⟫_ℂ)
    (hg : ∀ x, g x = ⟪w,Φ x w⟫_ℂ) :
    ‖f-g‖ ≤ (‖v‖ + ‖w‖) * ‖v-w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  intro a
  have h (u : H) : ‖Φ a u‖ ≤ ‖a‖ * ‖u‖ :=
    ((Φ a).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hΦ a) (norm_nonneg _))
  have he : (f-g) a = ⟪v,Φ a (v-w)⟫_ℂ + ⟪v-w,Φ a w⟫_ℂ := by
    change f a - g a = _
    rw [hf,hg,map_sub,inner_sub_right,inner_sub_left,sub_add_sub_cancel]
  rw [he]
  apply (norm_add_le _ _).trans
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) v (Φ a (v-w))).trans (mul_le_mul_of_nonneg_left
    (h (v-w)) (norm_nonneg _))
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) (v-w) (Φ a w)).trans (mul_le_mul_of_nonneg_left
    (h w) (norm_nonneg _))
  exact (add_le_add h1 h2).trans (by apply le_of_eq; ring)

theorem extension_perturbation (Φ : E → H →L[ℂ] H) (hΦ : ∀ a, ‖Φ a‖ ≤ ‖a‖)
    (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (f g : E →L[ℂ] ℂ) (hf : ∀ x, f x = ⟪v,Φ x v⟫_ℂ) (hg : ∀ x, g x = ⟪w,Φ x w⟫_ℂ)
    {r : ℝ} (hcone : ‖v-w‖ ^ 2 ≤ r) : dist f g ≤ 2 * Real.sqrt r := by
  rw [dist_eq_norm]
  have h := vector_perturbation Φ hΦ v w f g hf hg
  rw [hv,hw,one_add_one_eq_two] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hcone)) zero_le_two
end Vectors

section Fibres
variable {P L : Type*} [MetricSpace P] [NormedAddCommGroup L]

theorem diameter_comparison (F : P → Set L) (γ δ : P)
    (hn : ∀ y ∈ F δ, ‖y‖ ≤ 1)
    (hpert : ∀ f ∈ F γ, ∃ g ∈ F δ, dist f g ≤ 2 * Real.sqrt (dist γ δ)) :
    diam (F γ) ≤ diam (F δ) + 4 * Real.sqrt (dist γ δ) := by
  have hb : Bornology.IsBounded (F δ) :=
    (isBounded_closedBall (x := (0:L)) (r := 1)).subset (fun y hy => by
      rw [mem_closedBall,dist_zero_right]; exact hn y hy)
  apply diam_le_of_forall_dist_le (add_nonneg diam_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  intro x hx y hy
  obtain ⟨x',hx',he⟩ := hpert x hx
  obtain ⟨y',hy',he'⟩ := hpert y hy
  have ht := dist_triangle4 x x' y' y
  rw [dist_comm y' y] at ht
  linarith [dist_le_diam_of_mem hb hx' hy']

theorem diameter_of_orbit_limit (F : P → Set L) (γ δ : P) (u : ℕ → P)
    (ht : Tendsto u atTop (𝓝 δ)) (hi : ∀ n, diam (F γ) = diam (F (u n)))
    (hn : ∀ y ∈ F δ, ‖y‖ ≤ 1)
    (hp : ∀ n, ∀ f ∈ F (u n), ∃ g ∈ F δ, dist f g ≤ 2 * Real.sqrt (dist (u n) δ)) :
    diam (F γ) ≤ diam (F δ) := by
  have h := (Real.continuous_sqrt.tendsto _).comp (tendsto_iff_dist_tendsto_zero.mp ht)
  have hl := (h.const_mul 4).const_add (diam (F δ))
  rw [Real.sqrt_zero,mul_zero,add_zero] at hl
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards with n
  exact (hi n).le.trans (diameter_comparison F (u n) δ hn (hp n))

/-- Take P to be the normal state space and S its faithful states. The bound hwide uses the supremum
    of the faithful fiber diameters. The hypothesis horb combines homogeneity and diameter invariance. -/
theorem diameter_two (F : P → Set L) (S : Set P)
    (hn : ∀ δ, ∀ y ∈ F δ, ‖y‖ ≤ 1)
    (hpert : ∀ γ ∈ S, ∀ δ, ∀ f ∈ F γ, ∃ g ∈ F δ, dist f g ≤ 2 * Real.sqrt (dist γ δ))
    (hwide : ∀ ε : ℝ, 0 < ε → ∃ γ ∈ S, 2 < diam (F γ) + ε)
    (horb : ∀ γ ∈ S, ∀ δ ∈ S, ∃ u : ℕ → P, (∀ n, u n ∈ S) ∧
      Tendsto u atTop (𝓝 δ) ∧ ∀ n, diam (F γ) = diam (F (u n)))
    (hd : Dense S) (δ : P) : diam (F δ) = 2 := by
  have hupper (x : P) : diam (F x) ≤ 2 := by
    apply diam_le_of_forall_dist_le zero_le_two
    intro p hp q hq
    rw [dist_eq_norm]
    linarith [norm_sub_le p q,hn x p hp,hn x q hq]
  have hfaith (x : P) (hx : x ∈ S) : 2 ≤ diam (F x) := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨γ,hγ,hg⟩ := hwide ε hε
    obtain ⟨u,hu,ht,hi⟩ := horb γ hγ x hx
    have hl := diameter_of_orbit_limit F γ x u ht hi (hn x) (fun n => hpert _ (hu n) x)
    linarith
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd δ)
  have hi (n : ℕ) : diam (F (v 0)) = diam (F (v n)) :=
    (le_antisymm (hupper _) (hfaith _ (hv 0))).trans
      (le_antisymm (hupper _) (hfaith _ (hv n))).symm
  exact le_antisymm (hupper _) ((hfaith _ (hv 0)).trans
    (diameter_of_orbit_limit F _ δ v ht hi (hn δ) (fun n => hpert _ (hv n) δ)))

end Fibres
end PureSW
end