import SWStart.Envelope

/-! The block construction of Lemma 4.1. Finitely many isometries in the operator algebra represent
    mutually orthogonal projections, each equivalent to the identity. -/
noncomputable section
open Set
namespace PureSW
variable {A R : Type*} [CStarAlgebra A] [CStarAlgebra R]
variable {ι : Type*} [Fintype ι]

structure IsoPartition (v : ι → R) : Prop where
  iso : ∀ i, star (v i) * v i = 1
  orth : ∀ i j, i ≠ j → star (v i) * v j = 0
  total : ∑ i, v i * star (v i) = 1

def diagonalSum (v d : ι → R) : R := ∑ i, v i * d i * star (v i)

variable {v : ι → R}

theorem diagonalSum_right (h : IsoPartition v) (d : ι → R) (i : ι) :
    diagonalSum v d * v i = v i * d i := by
  classical
  unfold diagonalSum
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc,h.iso,mul_one]
  · intro j _ hne
    rw [mul_assoc,h.orth j i hne,mul_zero]
  · simp

theorem diagonalSum_left (h : IsoPartition v) (d : ι → R) (i : ι) :
    star (v i) * diagonalSum v d = d i * star (v i) := by
  classical
  unfold diagonalSum
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [← mul_assoc,← mul_assoc,h.iso,one_mul]
  · intro j _ hne
    rw [← mul_assoc,← mul_assoc,h.orth i j (Ne.symm hne),zero_mul,zero_mul]
  · simp

theorem partition_ext (h : IsoPartition v) {x y : R} (he : ∀ i, x * v i = y * v i) :
    x = y := by
  calc
    x = x * (∑ i, v i * star (v i)) := by rw [h.total,mul_one]
    _ = y * (∑ i, v i * star (v i)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,he,mul_assoc]
    _ = y := by rw [h.total,mul_one]

theorem partition_matrix_ext (h : IsoPartition v) {x y : R}
    (he : ∀ i j, star (v i) * x * v j = star (v i) * y * v j) : x = y := by
  have ht (i : ι) : star (v i)*x = star (v i)*y := partition_ext h (he i)
  calc
    x = (∑ i, v i * star (v i)) * x := by rw [h.total,one_mul]
    _ = (∑ i, v i * star (v i)) * y := by
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,ht,mul_assoc]
    _ = y := by rw [h.total,one_mul]

def sumRep (h : IsoPartition v) (π : ι → A →⋆ₐ[ℂ] R) : A →⋆ₐ[ℂ] R where
  toFun a := diagonalSum v (fun i => π i a)
  map_zero' := by simp [diagonalSum]
  map_one' := by simpa [diagonalSum] using h.total
  map_add' := by intro a b; simp [diagonalSum,mul_add,add_mul,Finset.sum_add_distrib]
  map_mul' := by
    intro a b
    apply partition_ext h
    intro i
    rw [diagonalSum_right h,mul_assoc,diagonalSum_right h,← mul_assoc,diagonalSum_right h,
      map_mul,mul_assoc]
  commutes' := by
    intro c
    apply partition_ext h
    intro i
    rw [diagonalSum_right h]
    exact (congrArg (fun z => v i * z) ((π i).commutes c)).trans (Algebra.commutes c (v i)).symm
  map_star' := by
    intro a
    simp only [diagonalSum,star_sum,star_mul,star_star,map_star,mul_assoc]

def NoIntertwiner (π τ : A →⋆ₐ[ℂ] R) : Prop :=
  ∀ T : R, (∀ a : A, T * τ a = π a * T) → T = 0

theorem off_diagonal_zero (h : IsoPartition v) (π : ι → A →⋆ₐ[ℂ] R)
    {i j : ι} (hd : NoIntertwiner (π i) (π j)) {T : R}
    (hT : ∀ a : A, Commute T (sumRep h π a)) :
    star (v i) * T * v j = 0 := by
  apply hd
  intro a
  have h1 : sumRep h π a * v j = v j * π j a := diagonalSum_right h (fun i => π i a) _
  have h2 : star (v i) * sumRep h π a = π i a * star (v i) :=
    diagonalSum_left h (fun i => π i a) _
  rw [mul_assoc,← h1,← mul_assoc,mul_assoc (star (v i)) T,(hT a).eq,
    ← mul_assoc (star (v i)),h2]
  simp only [mul_assoc]

theorem central_range_projection (h : IsoPartition v) (π : ι → A →⋆ₐ[ℂ] R)
    (hd : ∀ i j, i ≠ j → NoIntertwiner (π i) (π j)) {T : R}
    (hT : ∀ a : A, Commute T (sumRep h π a)) (k : ι) :
    Commute T (v k * star (v k)) := by
  apply partition_matrix_ext h
  intro i j
  rw [mul_assoc (star (v i)) (T * _), mul_assoc T, mul_assoc (v k) (star (v k)) (v j),
    ← mul_assoc (star (v i)) (v k * star (v k)) T,← mul_assoc (star (v i)) (v k)]
  by_cases hik : i = k
  · subst i
    rw [h.iso,one_mul]
    by_cases hjk : j = k
    · subst j; simp only [mul_assoc,h.iso,mul_one]
    · rw [h.orth k j (Ne.symm hjk),mul_zero,mul_zero,mul_zero,
        off_diagonal_zero h π (hd k j (Ne.symm hjk)) hT]
  · rw [h.orth i k hik,zero_mul,zero_mul,zero_mul]
    by_cases hjk : j = k
    · subst j
      rw [h.iso,mul_one,← mul_assoc,off_diagonal_zero h π (hd i k hik) hT]
    · rw [h.orth k j (Ne.symm hjk),mul_zero,mul_zero,mul_zero]

theorem sumRep_fixed (h : IsoPartition v) (π : ι → A →⋆ₐ[ℂ] R)
    (b : A) (w : R) (he : ∀ i, π i b = w) (hc : ∀ i, Commute (v i) w) :
    sumRep h π b = w := by
  apply partition_ext h
  intro i
  exact (diagonalSum_right h (fun j => π j b) i).trans
    ((congrArg (fun t => v i * t) (he i)).trans (hc i).eq)

theorem range_projection_commutes (h : IsoPartition v) (π : ι → A →⋆ₐ[ℂ] R)
    (k : ι) (a : A) : Commute (v k * star (v k)) (sumRep h π a) := by
  change (v k * star (v k)) * diagonalSum v (fun i => π i a) =
    diagonalSum v (fun i => π i a) * (v k * star (v k))
  rw [mul_assoc,diagonalSum_left h,← mul_assoc,← mul_assoc,diagonalSum_right h]

theorem commute_span {s : Set R} {T : R} (hc : ∀ x ∈ s, Commute T x) :
    ∀ x ∈ Submodule.span ℂ s, Commute T x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact hc z hz
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx =>
    show T * (c • x) = (c • x) * T
    rw [smul_mul_assoc,mul_smul_comm,hx.eq]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The assembly step of Lemma 4.1 takes disjoint representations after amplification and transport as input.
    It controls the entire complex linear span of the range projections. -/
theorem assemble_central (B : StarSubalgebra ℂ A) (ρ : Rep A H)
    {w : ι → (H →L[ℂ] H)} (h : IsoPartition w) (hw : ∀ i, ∀ b ∈ B, Commute (w i) (ρ b))
    (π : ι → Rep A H) (hf : ∀ i, ExtendsOn B ρ (π i))
    (hd : ∀ i j, i ≠ j → NoIntertwiner (π i) (π j))
    (D : Set (H →L[ℂ] H))
    (hD : D ⊆ (Submodule.span ℂ (Set.range fun i => w i * star (w i)) : Set (H →L[ℂ] H))) :
    ∃ σ : Rep A H, ExtendsOn B ρ σ ∧ CentralBlock σ D := by
  refine ⟨sumRep h π,fun b hb => sumRep_fixed h π b _ (fun i => hf i _ hb)
    (fun i => hw i b hb),?_,?_⟩
  · intro d hd' a
    apply Commute.symm
    apply commute_span _ d (hD hd')
    rintro _ ⟨i,rfl⟩
    exact (range_projection_commutes h π i a).symm
  · intro T ht d hd'
    apply commute_span _ d (hD hd')
    rintro _ ⟨i,rfl⟩
    exact central_range_projection h π hd ht i

open Filter
open scoped InnerProductSpace Topology

/-- A single net tending to I in one representation and to 0 in the other suffices for disjointness. -/
theorem disjoint_of_weak_limits (π τ : Rep A H) {J : Type*} {l : Filter J} [l.NeBot]
    (a : J → A)
    (hπ : ∀ x y, Tendsto (fun i => ⟪π (a i) x,y⟫_ℂ) l (𝓝 ⟪x,y⟫_ℂ))
    (hτ : ∀ x y, Tendsto (fun i => ⟪τ (a i) x,y⟫_ℂ) l (𝓝 0)) :
    NoIntertwiner π τ := by
  intro T ht
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪T x,y⟫_ℂ = ⟪(0:H),y⟫_ℂ
  rw [inner_zero_left]
  apply tendsto_nhds_unique (hπ (T x) y)
  apply (hτ x (T.adjoint y)).congr'
  apply Eventually.of_forall
  intro i
  have he : T (τ (a i) x) = π (a i) (T x) := DFunLike.congr_fun (ht (a i)) x
  change ⟪τ (a i) x,T.adjoint y⟫_ℂ = ⟪π (a i) (T x),y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,he]

end PureSW
end