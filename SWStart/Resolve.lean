import SWStart.Partition
import SWStart.Weighted

/-! A finite-test version of diagonal uniqueness. With a summable sequence of error bounds,
    purity tests on block vectors give uniqueness throughout the extension compactification. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def Resolves (π : Rep A H) {m : ℕ → ℕ} (P : ∀ n, Fin (m n) → H →L[ℂ] H) : Prop :=
  ∀ (x : H) (a : A), ∀ δ : ℝ, 0 < δ → ∃ K : Finset (A × ℂ),
    ∀ᶠ n in atTop, ∃ q : Fin (m n) → A × ℂ, (∀ i, q i ∈ K) ∧
      (∑ i, (vectorFunctional π (P n i x) (probe a (q i).1 (q i).2)).re) ≤ δ

theorem small_of_each_budget {c r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → r ≤ ε*c) : r = 0 := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c
  rw [zero_mul] at ht
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun _ => h _ (by positivity))) hr

theorem budget_sum (s : Finset ℕ) : (∑ k ∈ s, (1/(2:ℝ))^k) ≤ 2 := by
  exact (summable_geometric_two.sum_le_tsum s (fun k _ => by positivity)).trans_eq tsum_geometric_two

variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H} {π : Rep A H}
variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] [SeparableSpace A] (ρ : Rep A H)

set_option maxHeartbeats 750000 in
theorem resolved_forms (hsep : SeparatesOn (B : Set A) (pureStates A))
    (he : ExtendsOn B ρ π) (hp : ∀ n, Partition (P n))
    (hc : ∀ n i a, Commute (P n i) (π a)) (hr : Resolves π P)
    (p : Envelope B ρ) (hd : ∀ n i a, Commute (P n i) (observe B ρ p a))
    (a : A) (x : H) : ⟪x,π a x⟫_ℂ = ⟪x,observe B ρ p a x⟫_ℂ := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply small_of_each_budget (c := ‖x‖^2 + 2 * ‖a‖ * 2) (norm_nonneg _)
  intro ε hε
  let d (k : ℕ) := ε * (1/(2:ℝ))^k / weightAt k
  have hd' (k : ℕ) : 0 < d k := div_pos (by positivity) (weight_pos k)
  choose K hK using fun k => hr x (denseSeq A (Nat.unpair k).1) _ (hd' k)
  obtain ⟨s,hs⟩ := weighted_control B ρ hsep π he p a hε K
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

theorem unique_of_resolution (hsep : SeparatesOn (B : Set A) (pureStates A))
    (he : ExtendsOn B ρ π) (hp : ∀ n, Partition (P n))
    (hc : ∀ n i a, Commute (P n i) (π a)) (hr : Resolves π P)
    {D : ℕ → Set (H →L[ℂ] H)} (hm : ∀ n i, P n i ∈ D n) :
    UniqueOnDiagonal B ρ π D := by
  intro p hd a
  have h := resolved_forms B ρ hsep he hp hc hr p (fun n i => hd n _ (hm n i)) a
  have h' : (observe B ρ p a).toLinearMap = (π a).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪observe B ρ p a x,x⟫_ℂ = ⟪π a x,x⟫_ℂ
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h x).symm
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h' x

end PureSW
end