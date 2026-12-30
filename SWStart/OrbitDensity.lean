import SWStart.Diagonals

/-! Unitary conjugation for finite block decompositions in Lemma 2.4.
    For each target decomposition, assemble a unitary in the commutant of B from isometries. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {A R : Type*} [CStarAlgebra A] [CStarAlgebra R]
variable {ι : Type*} [Fintype ι] {v w : ι → R}

def matchSum (v w : ι → R) := ∑ i, v i * star (w i)

theorem matchSum_right (hw : IsoPartition w) (v : ι → R) (i : ι) :
    matchSum v w * w i = v i := by
  classical
  unfold matchSum
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc,hw.iso,mul_one]
  · intro j _ hj
    rw [mul_assoc,hw.orth j i hj,mul_zero]
  · simp

theorem matchSum_star (v w : ι → R) : star (matchSum v w) = matchSum w v := by
  simp [matchSum,star_sum,star_mul]

theorem matchSum_mul (hv : IsoPartition v) (hw : IsoPartition w) :
    matchSum v w * matchSum w v = 1 := by
  apply partition_ext hv
  intro i
  rw [mul_assoc,matchSum_right hv,matchSum_right hw,one_mul]

theorem matchSum_unitary (hv : IsoPartition v) (hw : IsoPartition w) :
    matchSum v w ∈ unitary R := by
  constructor
  · rw [matchSum_star,matchSum_mul hw hv]
  · rw [matchSum_star,matchSum_mul hv hw]

theorem matchSum_intertwines (hw : IsoPartition w) (v : ι → R)
    {S T : R} (he : ∀ i, Commute (w i) S) (hf : ∀ i, T * v i = v i * S) :
    matchSum v w * S = T * matchSum v w := by
  apply partition_ext hw
  intro i
  rw [mul_assoc,← (he i).eq,← mul_assoc,matchSum_right hw,mul_assoc T,matchSum_right hw,hf]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ τ : Rep A H)

def OrbitMember (π : Rep A H) : Prop :=
  ∃ u ∈ unitary (H →L[ℂ] H), (∀ b ∈ B, Commute u (ρ b)) ∧
    ∀ a, u * τ a = π a * u

def InfiniteMultiplicity (τ : Rep A H) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∃ w : Fin m → (H →L[ℂ] H), IsoPartition w ∧
      ∀ i, ∀ a, Commute (w i) (τ a)

theorem orbit_partition (ht : ExtendsOn B ρ τ) (hi : InfiniteMultiplicity τ)
    {S : Set (H →L[ℂ] H)} (hp : FullPartition B ρ S) :
    ∃ z : Xset B ρ, OrbitMember B ρ τ (extRep B ρ z) ∧
      ∀ d ∈ S, ∀ a, Commute d (extRep B ρ z a) := by
  obtain ⟨m,u,hu,hf,hs⟩ := hp
  by_cases hm : m = 0
  · subst m
    have h01 : (0 : H →L[ℂ] H) = 1 := by simpa using hu.total
    let _ : Subsingleton (H →L[ℂ] H) := subsingleton_of_zero_eq_one h01
    obtain ⟨z⟩ := Xset_nonempty B ρ
    exact ⟨z,⟨1,(unitary _).one_mem,fun _ _ => Commute.one_left _,fun _ => Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨w,hw,hc⟩ := hi m hm
  let π := sumRep hu (fun _ => τ)
  have he : ExtendsOn B ρ π := fun b hb => sumRep_fixed hu (fun _ => τ) b _
    (fun _ => ht b hb) (fun i => hf i b hb)
  obtain ⟨z,hz⟩ := extRep_surjective B ρ π he
  have hconj (a : A) : matchSum u w * τ a = π a * matchSum u w :=
    matchSum_intertwines hw u (fun i => hc i a) (fun i => diagonalSum_right hu (fun _ => τ a) i)
  refine ⟨z,?_⟩
  rw [hz]
  refine ⟨⟨matchSum u w,matchSum_unitary hu hw,?_,hconj⟩,?_⟩
  · intro b hb
    have ht' := hconj b
    rw [ht b hb,he b hb] at ht'
    exact ht'
  · intro d hd a
    apply Commute.symm
    apply commute_span _ d (hs hd)
    rintro _ ⟨i,rfl⟩
    exact (range_projection_commutes hu (fun _ => τ) i a).symm

/-- Density of representations with diagonal uniqueness suffices. The given representation need not itself be an amplification. -/
def Lockable (π : Rep A H) : Prop :=
  ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧
    (∀ n, FullPartition B ρ (D n)) ∧ UniqueOnDiagonal B ρ π D

theorem orbit_dense (ht : ExtendsOn B ρ τ) (hi : InfiniteMultiplicity τ)
    (hd : Dense {z : Xset B ρ | Lockable B ρ (extRep B ρ z)}) :
    Dense {z : Xset B ρ | OrbitMember B ρ τ (extRep B ρ z)} := by
  intro p
  apply mem_closure_iff.mpr
  intro V ho hp
  obtain ⟨z,hz,D,hm,hfull,hu⟩ := mem_closure_iff.mp (hd p) V ho hp
  obtain ⟨n,hn⟩ := lock_extension B ρ hm hu V ho hz
  obtain ⟨w,hw,hc⟩ := orbit_partition B ρ τ ht hi (hfull n)
  exact ⟨w,hn n le_rfl w hc,hw⟩

theorem nonscalar_of_multiplicity (ht : ExtendsOn B ρ τ) (hi : InfiniteMultiplicity τ)
    {e : H} (he : ‖e‖ = 1) : ¬ ScalarCommutant ρ (B : Set A) := by
  intro h
  obtain ⟨w,hw,hc⟩ := hi 2 (by decide)
  obtain ⟨r,hr⟩ := h (w 0) (fun b hb => by rw [← ht b hb]; exact hc 0 b)
  have heq : w 0 * star (w 0) = 1 := by
    calc
      _ = star (w 0) * w 0 := by
        rw [hr,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      _ = 1 := hw.iso _
  have hzero : w 1 = 0 := by
    calc
      w 1 = w 0 * star (w 0) * w 1 := by rw [heq,one_mul]
      _ = 0 := by rw [mul_assoc,hw.orth 0 1 (by decide),mul_zero]
  have h01 := hw.iso 1
  rw [hzero,mul_zero] at h01
  have hz : (0:H) = e := DFunLike.congr_fun h01 e
  rw [← hz,norm_zero] at he
  exact zero_ne_one he

end PureSW
end