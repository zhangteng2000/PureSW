import SWStart.StepAlgebra

/-! Minimal projections at finite levels and their refinement relations. -/
noncomputable section
open Set
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ} {P : Fin m → H →L[ℂ] H}

theorem partition_scalar (h : Partition P) (i : Fin m) (T : H →L[ℂ] H)
    (ht : T ∈ Submodule.span ℂ (range P)) :
    ∃ z : ℂ, P i * T = z • P i := by
  induction ht using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    by_cases he : i = j
    · subst j
      exact ⟨1,by rw [h.square,one_smul]⟩
    exact ⟨0,by rw [h.orth i j he,zero_smul]⟩
  | zero => exact ⟨0,by rw [mul_zero,zero_smul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨z+w,by rw [mul_add,hz,hw,add_smul]⟩
  | smul c a _ ha =>
    obtain ⟨z,hz⟩ := ha
    exact ⟨c*z,by rw [mul_smul_comm,hz,mul_smul]⟩

theorem projection_split (h : Partition P) (i : Fin m) {d : H →L[ℂ] H}
    (hd : d ∈ Submodule.span ℂ (range P)) (he : d*d = d) :
    P i*d = 0 ∨ P i*d = P i := by
  obtain ⟨z,hz⟩ := partition_scalar h i d hd
  by_cases h0 : z = 0
  · exact Or.inl (by rw [hz,h0,zero_smul])
  right
  apply smul_right_injective _ h0
  change z • (P i*d) = z • P i
  rw [← smul_mul_assoc,← hz,mul_assoc,he]

variable {M : ℕ → ℕ} {Q : ∀ n, Fin (M n) → H →L[ℂ] H}
    {D : ℕ → Set (H →L[ℂ] H)}

structure Levels (D : ℕ → Set (H →L[ℂ] H)) (Q : ∀ n, Fin (M n) → H →L[ℂ] H) : Prop where
  part : ∀ n, Partition (Q n)
  mem : ∀ n i, Q n i ∈ D n
  span : ∀ n, D n ⊆ (Submodule.span ℂ (range (Q n)) : Set (H →L[ℂ] H))

theorem refining_of_levels (h : Levels D Q) (hm : Monotone D) : Refining Q := by
  refine ⟨h.part,fun n i k hk j => ?_⟩
  exact projection_split (h.part k) j (h.span k (hm hk (h.mem n i))) ((h.part n).square i)

end PureSW
end