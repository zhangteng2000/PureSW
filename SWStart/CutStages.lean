import SWStart.Levels

/-! A common refinement of two commuting finite decompositions by projections. -/
noncomputable section
open Set
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pairCut (p : H →L[ℂ] H) (i : Fin 2) := if i = 0 then p else 1 - p

theorem pairCut_partition {p : H →L[ℂ] H} (hs : star p = p) (hi : p*p = p) :
    Partition (pairCut p) := by
  constructor
  · intro i
    unfold pairCut
    split
    · exact hs
    · rw [star_sub,star_one,hs]
  · intro i
    unfold pairCut
    split
    · exact hi
    · rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]
  · intro i j hij
    have h (t : Fin 2) : t = 0 ∨ t = 1 := by omega
    rcases h i with rfl|rfl <;> rcases h j with rfl|rfl <;>
      simp_all [pairCut,sub_mul,mul_sub]
  · rw [Fin.sum_univ_two]
    simp [pairCut]

variable {m k : ℕ} {P : Fin m → H →L[ℂ] H} {Q : Fin k → H →L[ℂ] H}

def jointCut (P : Fin m → H →L[ℂ] H) (Q : Fin k → H →L[ℂ] H) (i : Fin (m*k)) :=
  P (finProdFinEquiv.symm i : Fin m × Fin k).1 * Q (finProdFinEquiv.symm i : Fin m × Fin k).2

theorem joint_partition (hp : Partition P) (hq : Partition Q)
    (hc : ∀ i j, Commute (P i) (Q j)) : Partition (jointCut P Q) := by
  have he (i i' : Fin m) (j j' : Fin k) :
      (P i*Q j)*(P i'*Q j') = (P i*P i')*(Q j*Q j') := by
    rw [mul_assoc,← mul_assoc (Q j),← (hc _ _).eq,mul_assoc (P i'),← mul_assoc]
  constructor
  · intro i
    rw [jointCut,star_mul,hp.self,hq.self,(hc _ _).eq]
  · intro i
    rw [jointCut,he,hp.square,hq.square]
  · intro i j hij
    rw [jointCut,jointCut,he]
    by_cases h : (finProdFinEquiv.symm i : Fin m × Fin k).1 = (finProdFinEquiv.symm j : Fin m × Fin k).1
    · have hn : (finProdFinEquiv.symm i : Fin m × Fin k).2 ≠ (finProdFinEquiv.symm j : Fin m × Fin k).2 :=
        fun h' => hij (finProdFinEquiv.symm.injective (Prod.ext h h'))
      rw [hq.orth _ _ hn,mul_zero]
    · rw [hp.orth _ _ h,zero_mul]
  · have heq := Equiv.sum_comp (finProdFinEquiv.symm : Fin (m*k) ≃ Fin m × Fin k)
      (fun t => P t.1 * Q t.2)
    unfold jointCut
    rw [heq,Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hq.total,mul_one,hp.total]

omit [CompleteSpace H] in
theorem joint_mem (P : Fin m → H →L[ℂ] H) (Q : Fin k → H →L[ℂ] H) (i : Fin m) (j : Fin k) :
    P i * Q j ∈ Submodule.span ℂ (range (jointCut P Q)) := by
  apply Submodule.subset_span
  exact ⟨finProdFinEquiv (i,j),by simp [jointCut]⟩

theorem joint_left (P : Fin m → H →L[ℂ] H) (hq : Partition Q) :
    Submodule.span ℂ (range P) ≤ Submodule.span ℂ (range (jointCut P Q)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : ∑ j, P i * Q j ∈ Submodule.span ℂ (range (jointCut P Q)) :=
    Submodule.sum_mem _ fun j _ => joint_mem P Q i j
  rwa [← Finset.mul_sum,hq.total,mul_one] at h

theorem joint_right (hp : Partition P) (Q : Fin k → H →L[ℂ] H) (j : Fin k) :
    Q j ∈ Submodule.span ℂ (range (jointCut P Q)) := by
  have h : ∑ i, P i * Q j ∈ Submodule.span ℂ (range (jointCut P Q)) :=
    Submodule.sum_mem _ fun i _ => joint_mem P Q i j
  rwa [← Finset.sum_mul,hp.total,one_mul] at h

end PureSW
end


/-! Organize a countable commuting family of projections into increasing finite-dimensional stages. -/
noncomputable section
open Set
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure CutStage (S : Set (H →L[ℂ] H)) where
  size : ℕ
  cut : Fin size → H →L[ℂ] H
  part : Partition cut
  red : ∀ i, ∀ a ∈ S, Commute (cut i) a

variable {S : Set (H →L[ℂ] H)}

def initialStage (S : Set (H →L[ℂ] H)) : CutStage S where
  size := 1
  cut _ := 1
  part := ⟨fun _ => star_one _,fun _ => one_mul _,fun _ _ h =>
    (h (Subsingleton.elim _ _)).elim,by simp⟩
  red := fun _ _ _ => Commute.one_left _

def addCut (s : CutStage S) {p : H →L[ℂ] H} (hm : p ∈ S)
    (h : star p = p ∧ p*p = p ∧ ∀ a ∈ S, Commute p a) : CutStage S where
  size := s.size * 2
  cut := jointCut s.cut (pairCut p)
  part := joint_partition s.part (pairCut_partition h.1 h.2.1) (by
    intro i j
    have he := s.red i p hm
    unfold pairCut
    split
    · exact he
    · exact (Commute.one_right _).sub_right he)
  red := by
    intro i a ha
    unfold jointCut
    apply (s.red _ _ ha).mul_left
    unfold pairCut
    split
    · exact h.2.2 a ha
    · exact (Commute.one_left _).sub_left (h.2.2 a ha)

def cutSpan (s : CutStage S) := Submodule.span ℂ (range s.cut)

theorem cutSpan_star (s : CutStage S) (a : H →L[ℂ] H) (ha : a ∈ cutSpan s) :
    star a ∈ cutSpan s := by
  unfold cutSpan at *
  induction ha using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [s.part.self]
    exact Submodule.subset_span (mem_range_self _)
  | zero => simp
  | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha

theorem levels_containing (q : ℕ → H →L[ℂ] H)
    (hmem : ∀ i, q i ∈ S)
    (hq : ∀ i, star (q i) = q i ∧ q i*q i = q i ∧ ∀ a ∈ S, Commute (q i) a) :
    ∃ (D : ℕ → Set (H →L[ℂ] H)) (m : ℕ → ℕ) (P : ∀ n, Fin (m n) → H →L[ℂ] H),
      Levels D P ∧ Monotone D ∧ (∀ n, q n ∈ D (n+1)) ∧
      (∀ n, ∀ d ∈ D n, star d ∈ D n) ∧ ∀ n, ∀ d ∈ D n, ∀ a ∈ S, Commute d a := by
  let t : ℕ → CutStage S := Nat.rec (initialStage S) (fun n s => addCut s (hmem n) (hq n))
  let D (n : ℕ) := (cutSpan (t n) : Set (H →L[ℂ] H))
  refine ⟨D,fun n => (t n).size,fun n => (t n).cut,
    ⟨fun n => (t n).part,fun _ _ => Submodule.subset_span (mem_range_self _),fun _ => Subset.rfl⟩,
    ?_,?_,fun n => cutSpan_star (t n),?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    exact joint_left (t n).cut (pairCut_partition (hq n).1 (hq n).2.1)
  · intro n
    exact joint_right (t n).part (pairCut (q n)) 0
  · intro n d hd a ha
    apply Commute.symm
    apply commute_span _ d (show d ∈ Submodule.span ℂ (range (t n).cut) from hd)
    rintro _ ⟨i,rfl⟩
    exact ((t n).red i a ha).symm

end PureSW
end