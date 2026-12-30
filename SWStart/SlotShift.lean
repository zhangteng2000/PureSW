import SWStart.Copies

/-! Even and odd coordinates give complementary isometries. Powers of the adjoint of the odd-coordinate embedding converge strongly to zero. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem slot_family {f : ℕ → ℕ} (hf : Function.Injective f) :
    OrthogonalFamily ℂ (fun _ => H) (fun i => slot (f i)) := by
  intro i j hij x y
  rw [slot_inner,slot_eq,lp.coeFn_single,
    Pi.single_eq_of_ne (hf.ne hij),inner_zero_right]

def slotShift {f : ℕ → ℕ} (hf : Function.Injective f) : Copies H →L[ℂ] Copies H :=
  (slot_family (H := H) hf).linearIsometry.toContinuousLinearMap

variable {f : ℕ → ℕ} (hf : Function.Injective f)

theorem shift_slot (i : ℕ) (x : H) : slotShift hf (slot i x) = slot (f i) x :=
  (slot_family hf).linearIsometry_apply_single x

theorem shift_star (x : Copies H) (i : ℕ) : star (slotShift hf) x i = x (f i) := by
  apply ext_inner_left ℂ
  intro y
  rw [← slot_inner i y,← slot_inner (f i) y x]
  change ⟪slot i y,star (slotShift hf) x⟫_ℂ = ⟪slot (f i) y,x⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,shift_slot]

theorem shift_iso : star (slotShift (H := H) hf) * slotShift hf = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,star (slotShift hf) (slotShift hf x)⟫_ℂ = ⟪y,x⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (slot_family hf).linearIsometry.inner_map_map y x

theorem slot_outside (j : ℕ) (h : ∀ i, f i ≠ j) (x : H) :
    star (slotShift hf) (slot j x) = 0 := by
  apply lp.ext
  funext i
  rw [shift_star,slot_eq,lp.coeFn_single,Pi.single_eq_of_ne (h i)]
  rfl

theorem shift_copies_commute (σ : Rep A H) (a : A) :
    Commute (slotShift hf) (copiesRep σ a) := by
  apply copies_ext
  intro i x
  change slotShift hf (copiesRep σ a (slot i x)) = copiesRep σ a (slotShift hf (slot i x))
  rw [copies_slot,shift_slot,shift_slot,copies_slot]

theorem even_inj : Function.Injective (fun n : ℕ => 2*n) := by
  intro i j h
  dsimp only at h
  omega

theorem odd_inj : Function.Injective (fun n : ℕ => 2*n+1) := by
  intro i j h
  dsimp only at h
  omega

theorem slot_split : SplitPair (slotShift (H := H) even_inj) (slotShift odd_inj) := by
  have he (i : ℕ) (x : H) : star (slotShift even_inj) (slot (2*i+1) x) = 0 :=
    slot_outside even_inj _ (by intro j; omega) _
  have ho (i : ℕ) (x : H) : star (slotShift odd_inj) (slot (2*i) x) = 0 :=
    slot_outside odd_inj _ (by intro j; omega) _
  refine ⟨shift_iso even_inj,shift_iso odd_inj,?_,?_⟩
  · apply copies_ext
    intro i x
    change star (slotShift even_inj) (slotShift odd_inj (slot i x)) = 0
    rw [shift_slot]
    exact he i x
  · apply copies_ext
    intro i x
    have hor : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
    change slotShift even_inj (star (slotShift even_inj) (slot i x)) +
      slotShift odd_inj (star (slotShift odd_inj) (slot i x)) = slot i x
    rcases hor with h|h
    · rw [h,ho,map_zero,add_zero]
      have heq : slot (2*(i/2)) x = slotShift even_inj (slot (i/2) x) := (shift_slot even_inj _ _).symm
      rw [heq,← mul_apply_eq_comp (star (slotShift (H := H) even_inj)),shift_iso,one_apply_eq_self]
    · rw [h,he,map_zero,zero_add]
      have heq : slot (2*(i/2)+1) x = slotShift odd_inj (slot (i/2) x) := (shift_slot odd_inj _ _).symm
      rw [heq,← mul_apply_eq_comp (star (slotShift (H := H) odd_inj)),shift_iso,one_apply_eq_self]

theorem shift_coordinate (x : Copies H) (n i : ℕ) :
    ∃ j ≥ n, star (slotShift odd_inj ^ n) x i = x j := by
  induction n generalizing i x with
  | zero => exact ⟨i,Nat.zero_le i,by rw [pow_zero,star_one,one_apply_eq_self]⟩
  | succ n ih =>
    rw [pow_succ',star_mul,mul_apply_eq_comp]
    obtain ⟨j,hj,he⟩ := ih (star (slotShift odd_inj) x) i
    exact ⟨2*j+1,by omega,he.trans (shift_star odd_inj x j)⟩

theorem odd_tail : TailVanishes (slotShift (H := H) odd_inj) := by
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := ((copies_sum x).eventually (Metric.ball_mem_nhds _ hε)).exists
  let y := ∑ i ∈ s, slot i (x i)
  have hy : ‖x-y‖ < ε := by
    rw [← dist_eq_norm,dist_comm]
    exact hs
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  let t := slotShift (H := H) odd_inj ^ n
  have hzero : star t y = 0 := by
    apply lp.ext
    funext i
    obtain ⟨j,hj,he⟩ := shift_coordinate y n i
    change star t y i = 0
    refine he.trans ?_
    unfold y
    rw [lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≤ s.sup id := Finset.le_sup (f := id) hk
    rw [slot_eq,lp.coeFn_single,Pi.single_eq_of_ne (show j ≠ k from by omega)]
  have ht : star t * t = 1 := iso_power (slot_split (H := H)).right n
  have hle : ‖star t‖ ≤ 1 := by
    have hn' : ‖star t‖ = ‖t‖ := ContinuousLinearMap.adjoint.norm_map t
    rw [hn']
    exact t.opNorm_le_bound zero_le_one fun z => by rw [one_mul,iso_norm_apply ht]
  rw [Real.dist_eq,sub_zero,abs_norm]
  change ‖star t x‖ < ε
  have he : star t (x-y) = star t x := by rw [map_sub,hzero,sub_zero]
  rw [← he]
  exact lt_of_le_of_lt ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hle)) hy

theorem copies_shift_model (σ : Rep A H) : ShiftModel (copiesRep σ) :=
  ⟨⟨_,_,slot_split,odd_tail,shift_copies_commute even_inj σ,shift_copies_commute odd_inj σ⟩⟩

end PureSW
end