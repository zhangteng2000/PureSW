import SWStart.Levels
import SWStart.DoubleCommutant
import SWStart.Resolve

/-! Diagonal uniqueness in the separable case. We prove the result directly in the pointwise weak operator compactification.
    The proof avoids both the standard representation of the bidual and decomposition theorems for general completely positive maps. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H}
    {π : Rep A H} {D : ℕ → Set (H →L[ℂ] H)}

theorem probe_energy (π : Rep A H) (x : H) (a c : A) (z : ℂ) :
    (vectorFunctional π x (probe a c z)).re =
      ‖π (1-star c) x‖^2 + ‖π (c*(a-z • (1:A))) x‖^2 := by
  rw [probe,map_add,Complex.add_re,← cyclic_norm,← cyclic_norm]
  rfl

theorem piece_energy {R T : H →L[ℂ] H} (hs : star R = R) (hc : ∀ a, Commute R (π a))
    {x y : H} {c : A} {z : ℂ} (hy : R y = z • R x)
    (he : R * T = π c * R) (hf : T * R = π c * R) (a : A) :
    (vectorFunctional π (R x) (probe a c z)).re =
      ‖R (x-star T x)‖^2 + ‖R (T (π a x-y))‖^2 := by
  have ht := congrArg star hf
  rw [star_mul,star_mul,hs,← map_star,(hc (star c)).eq] at ht
  have hr : R (star T x) = π (star c) (R x) := DFunLike.congr_fun ht x
  have hl : R (T (π a x-y)) = π c (R (π a x-y)) := DFunLike.congr_fun he _
  have ha : R (π a x) = π a (R x) := DFunLike.congr_fun (hc a).eq x
  rw [probe_energy,hl,map_sub R,hr,map_sub R,ha,hy,map_sub π,map_one,sub_apply,
    one_apply_eq_self,map_mul,mul_apply_eq_comp,map_sub π,map_smul,map_one,sub_apply,
    smul_apply,one_apply_eq_self]

set_option maxHeartbeats 600000 in
theorem resolution_of_maximal (h : Refining P)
    (hc : ∀ n i a, Commute (P n i) (π a)) (hm : Determining π D)
    (hs : ∀ n, D n ⊆ (Submodule.span ℂ (range (P n)) : Set (H →L[ℂ] H))) :
    Resolves π P := by
  classical
  intro x a δ hd
  obtain ⟨y,hy,T,hT,hle⟩ := step_approx h hc hm hs x (π a x) hd
  obtain ⟨K,hK,hk⟩ := hT
  obtain ⟨L,hL,hl⟩ := hy
  refine ⟨(hK.prod hL).toFinset,?_⟩
  filter_upwards [hk,hl] with n ht hv
  choose c hkc he hf using ht
  choose z hlz hz using hv
  refine ⟨fun i => (c i,z i),fun i => (hK.prod hL).mem_toFinset.mpr ⟨hkc i,hlz i⟩,?_⟩
  have eq (i : Fin (m n)) := piece_energy ((h.part n).self i) (hc n i)
    (hz i) (he i) (hf i) a
  simp only [eq,Finset.sum_add_distrib,partition_energy (h.part n)]
  exact hle

/-- Lemma 2.1 for the closure used in the subsequent proofs. -/
theorem unique_of_determining [SeparableSpace A] (B : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] (ρ : Rep A H)
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (he : ExtendsOn B ρ π)
    (hm : Monotone D) (hc : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a))
    (hmax : Determining π D) (h : Levels D P) : UniqueOnDiagonal B ρ π D := by
  have hpc : ∀ n i a, Commute (P n i) (π a) := fun n i => hc n _ (h.mem n i)
  exact unique_of_resolution B ρ hsep he h.part hpc
    (resolution_of_maximal (refining_of_levels h hm) hpc hmax h.span) h.mem

theorem diagonal_uniqueness [SeparableSpace A] (B : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] (ρ : Rep A H)
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (he : ExtendsOn B ρ π)
    (hm : Monotone D) (hc : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a))
    (hmax : MaximalDiagonal π D) (h : Levels D P) : UniqueOnDiagonal B ρ π D := by
  exact unique_of_determining B ρ hsep he hm hc (determining_of_maximal hmax) h

end PureSW
end