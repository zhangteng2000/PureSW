import SWStart.Basic

/-! Step 2 of Lemma 5.1. One increasing sequence enforces algebraic closure and the distance constraints. -/
open TopologicalSpace Set Metric
noncomputable section
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

private def distances (B T : Set A) : Set A :=
  {x | infDist x (B ∩ T) = infDist x B}

private lemma closed_distances (B T : Set A) : IsClosed (distances B T) :=
  isClosed_eq (continuous_infDist_pt _) (continuous_infDist_pt _)

/-- Adjoin countably many approximants while preserving separability. No nearest point is needed. -/
private theorem choose_witnesses (B : StarSubalgebra ℂ A)
    (s : Set A) (hs : IsSeparable s) :
    ∃ w : Set A, w.Countable ∧
      ∀ t : Set A, w ⊆ t → s ⊆ distances (B : Set A) t := by
  obtain ⟨d, hdc, hsd⟩ := hs
  have hne : (B : Set A).Nonempty := ⟨0, B.zero_mem⟩
  have hnear (x : A) (k : ℕ) :
      ∃ b ∈ (B : Set A), dist x b < infDist x (B : Set A) + 1 / ((k : ℝ) + 1) :=
    (infDist_lt_iff hne).mp (lt_add_of_pos_right _
      (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)))
  choose b hb hdist using hnear
  refine ⟨⋃ k : ℕ, (fun x => b x k) '' d, countable_iUnion (fun k => hdc.image _), ?_⟩
  intro t ht
  refine hsd.trans (closure_minimal ?_ (closed_distances _ _))
  intro x hx
  have hmem (k : ℕ) : b x k ∈ (B : Set A) ∩ t :=
    ⟨hb x k, ht (mem_iUnion.mpr ⟨k, x, hx, rfl⟩)⟩
  refine le_antisymm (le_of_forall_pos_lt_add ?_)
    (infDist_le_infDist_of_subset inter_subset_left ⟨_, hmem 0⟩)
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact lt_of_le_of_lt (infDist_le_dist_of_mem (hmem k))
    ((hdist x k).trans (add_lt_add_right hk _))

private def grows (B : StarSubalgebra ℂ A) (s t : Set A) : Prop :=
  s ⊆ t ∧ (∀ z : ℂ, algebraMap ℂ A z ∈ t) ∧
  (∀ x ∈ s, star x ∈ t) ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ t) ∧
  (∀ x ∈ s, ∀ y ∈ s, x * y ∈ t) ∧
  (∀ u : Set A, t ⊆ u → s ⊆ distances (B : Set A) u)

private theorem grow (B : StarSubalgebra ℂ A) (s : Set A) (hs : IsSeparable s) :
    ∃ t : Set A, IsSeparable t ∧ grows B s t := by
  obtain ⟨w, hw, hwd⟩ := choose_witnesses B s hs
  have hconst : IsSeparable (Set.range (algebraMap ℂ A)) :=
    isSeparable_range (continuous_algebraMap ℂ A)
  have hadd := (hs.prod hs).image (continuous_add : Continuous (fun p : A × A => p.1 + p.2))
  have hmul := (hs.prod hs).image (continuous_mul : Continuous (fun p : A × A => p.1 * p.2))
  have hstar := hs.image (continuous_star : Continuous (star : A → A))
  refine ⟨_, hs.union (hconst.union (hstar.union (hadd.union (hmul.union hw.isSeparable)))),
    subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => Or.inr (Or.inl ⟨z, rfl⟩)
  · exact fun x hx => Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  · exact fun x hx y hy => Or.inr (Or.inr (Or.inr (Or.inl ⟨(x,y), ⟨hx,hy⟩, rfl⟩)))
  · exact fun x hx y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(x,y), ⟨hx,hy⟩, rfl⟩))))
  · exact fun u hu => hwd u (fun _ hx => hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))

/-- Step 2 of Lemma 5.1 gives the distance identity with any prescribed separable seed. -/
theorem separable_hull (B : StarSubalgebra ℂ A) (s : Set A) (hs : IsSeparable s) :
    ∃ C : StarSubalgebra ℂ A, IsClosed (C : Set A) ∧ SeparableSpace C ∧
      s ⊆ (C : Set A) ∧
      ∀ x ∈ (C : Set A), infDist x ((B : Set A) ∩ (C : Set A)) = infDist x (B : Set A) := by
  let T := {v : Set A // IsSeparable v}
  let next : T → T := fun v => ⟨(grow B v.val v.property).choose,
    (grow B v.val v.property).choose_spec.1⟩
  let f : ℕ → T := fun n => Nat.rec (motive := fun _ => T) ⟨s, hs⟩ (fun _ t => next t) n
  let S : ℕ → Set A := fun n => (f n).val
  have hst (n : ℕ) : grows B (S n) (S (n+1)) :=
    (grow B (f n).val (f n).property).choose_spec.2
  have hm : Monotone S := monotone_nat_of_le_succ fun n => (hst n).1
  let U : Set A := ⋃ n, S n
  have hU (n : ℕ) : S n ⊆ U := subset_iUnion S n
  have hpair {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
      ∃ n, x ∈ S n ∧ y ∈ S n := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact ⟨max i j, hm (le_max_left i j) hi, hm (le_max_right i j) hj⟩
  have hgen : (StarAlgebra.adjoin ℂ U : Set A) ⊆ U := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap r => exact hU 1 ((hst 0).2.1 r)
    | add x y _ _ hx hy =>
      obtain ⟨n, hn, hn'⟩ := hpair hx hy
      exact hU (n+1) ((hst n).2.2.2.1 x hn y hn')
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn, hn'⟩ := hpair hx hy
      exact hU (n+1) ((hst n).2.2.2.2.1 x hn y hn')
    | star x _ hx =>
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hU (n+1) ((hst n).2.2.1 x hn)
  let C := (StarAlgebra.adjoin ℂ U).topologicalClosure
  have hUC : U ⊆ (C : Set A) :=
    (StarAlgebra.subset_adjoin ℂ U).trans (StarSubalgebra.le_topologicalClosure _)
  have hsep : IsSeparable U := IsSeparable.iUnion (fun n => (f n).property)
  have hC : (C : Set A) ⊆ closure U := closure_mono hgen
  refine ⟨C, StarSubalgebra.isClosed_topologicalClosure _,
    (hsep.closure.mono hC).separableSpace, (hU 0).trans hUC, ?_⟩
  have hall : U ⊆ distances (B : Set A) (C : Set A) :=
    iUnion_subset fun n => (hst n).2.2.2.2.2 C ((hU (n+1)).trans hUC)
  exact fun _ hx => closure_minimal hall (closed_distances _ _) (hC hx)

/-- The closed star subalgebra generated by a separable set is separable. -/
theorem generated_separable (s : Set A) (hs : IsSeparable s) :
    SeparableSpace (StarAlgebra.adjoin ℂ s).topologicalClosure := by
  obtain ⟨C, hc, hsc, hsub, _⟩ := separable_hull (⊤ : StarSubalgebra ℂ A) s hs
  have hle := StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hsub) hc
  let _ : SeparableSpace C := hsc
  exact ((IsSeparable.of_subtype (C : Set A)).mono
    (show ((StarAlgebra.adjoin ℂ s).topologicalClosure : Set A) ⊆ C from hle)).separableSpace

end PureSW
end