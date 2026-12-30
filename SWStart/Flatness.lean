import SWStart.Transport
import SWStart.Moving

/-! Reduce the manuscript's flatness hypothesis to matrix coefficients for one fixed representation and one fixed sequence of finite decompositions.
    First extend the estimate by weak closure, then transport the diagonal algebra and uniqueness together. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The maximal abelian condition used here requires only weak approximation of commuting contractions by contractions at finite levels. -/
def MaximalDiagonal (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H)) : Prop :=
  ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ a, Commute T (π a)) →
    (∀ n, ∀ d ∈ D n, Commute T d) →
    matrixValues T ∈ closure {f | ∃ n, ∃ d ∈ D n, ‖d‖ ≤ 1 ∧ matrixValues d = f}

/-- A Popa-type estimate. A unitary chosen from the test vectors and tolerance controls all finite levels. -/
def FlatDiagonal (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H)) : Prop :=
  ∀ e x y : H, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ w ∈ unitary (H →L[ℂ] H), (∀ a, Commute w (π a)) ∧
      ∀ n, ∀ d ∈ D n, ‖d‖ ≤ 1 → ‖matrixTest (star w e) (star w x) (star w y) d‖ < ε

variable {π τ : Rep A H} {D : ℕ → Set (H →L[ℂ] H)}

theorem extend_test (hm : MaximalDiagonal τ D) {e x y : H} {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ n, ∀ d ∈ D n, ‖d‖ ≤ 1 → ‖matrixTest e x y d‖ < ε/2)
    (T : H →L[ℂ] H) (ht : ‖T‖ ≤ 1) (hc : ∀ a, Commute T (τ a))
    (hd : ∀ n, ∀ d ∈ D n, Commute T d) : ‖matrixTest e x y T‖ < ε := by
  let g (f : H × H → ℂ) := star (f (x,y)) - star (f (e,e)) * ⟪y,x⟫_ℂ
  have hg : Continuous g :=
    (continuous_apply _).star.sub ((continuous_apply _).star.mul continuous_const)
  have he (S : H →L[ℂ] H) : g (matrixValues S) = matrixTest e x y S := by
    simp only [g,matrixValues,matrixTest,Complex.star_def,inner_conj_symm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← he]
  apply closure_minimal _ (isClosed_le hg.norm continuous_const) (hm T ht hc hd)
  rintro _ ⟨n,d,h,hn,rfl⟩
  change ‖g (matrixValues d)‖ ≤ ε / 2
  rw [he]
  exact (hs n d h hn).le

theorem unitary_tests {u T : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (e x y : H) : matrixTest (star u e) (star u x) (star u y) (star u*T*u) =
    matrixTest e x y T := by
  have he (x : H) : u (star u x) = x := DFunLike.congr_fun hu.2 x
  have hi (x y : H) : ⟪star u x,star u y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,he]
  have ht (x : H) : (star u*T*u) (star u x) = star u (T x) := by
    change star u (T (u (star u x))) = _
    rw [he]
  rw [matrixTest,matrixTest,ht,ht,hi,hi,hi]

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

structure RegularChain (π : Rep A H) (D : ℕ → Set (H →L[ℂ] H)) : Prop where
  inc : Monotone D
  full : ∀ n, FullPartition B ρ (D n)
  comm : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a)
  star_mem : ∀ n, ∀ d ∈ D n, star d ∈ D n
  maximal : MaximalDiagonal π D

theorem small_after_rotation {U : H →L[ℂ] H}
    (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ b ∈ B, Commute U (ρ b)) (he : ∀ a, U*τ a = π a*U)
    (hm : Monotone D) (hp : ∀ n, FullPartition B ρ (D n))
    (hl : UniqueOnDiagonal B ρ τ D)
    {e x y : H} {ε : ℝ}
    (hs : ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ b ∈ B, Commute T (ρ b)) →
      (∀ n, ∀ d ∈ D n, Commute T d) →
      ‖matrixTest (star U e) (star U x) (star U y) T‖ < ε) :
    SmallDiagonal B ρ e x y ε π := by
  refine ⟨rotate U D,fun _ _ h => image_mono (hm h),
    fun n => rotate_partition B ρ hu hc n (hp n),rotate_unique B ρ hu hc he hl,?_⟩
  intro T ht hT hd
  rw [← unitary_tests hu]
  refine hs _ (pull_contract hu ht) (fun b hb => pull_commute hu (hc b hb).eq (hT b hb)) ?_
  intro n d h
  have heq : U*d = U*d*star U*U := by rw [mul_assoc,hu.1,mul_one]
  exact pull_commute hu heq (hd n _ ⟨d,h,rfl⟩)

theorem orbit_flat (ht : ExtendsOn B ρ τ) (hchain : RegularChain B ρ τ D)
    (hl : UniqueOnDiagonal B ρ τ D) (hf : FlatDiagonal τ D)
    (ho : OrbitMember B ρ τ π) {e : H} (he : ‖e‖ = 1) (x y : H)
    {ε : ℝ} (hε : 0 < ε) : SmallDiagonal B ρ e x y ε π := by
  obtain ⟨u,hu,hc,hi⟩ := ho
  have hnorm : ‖star u e‖ = 1 := (iso_norm_apply (star_unitary_mem hu).1 e).trans he
  obtain ⟨w,hw,hwc,hbound⟩ := hf (star u e) (star u x) (star u y)
    hnorm (ε/2) (half_pos hε)
  have hB (b : A) (hb : b ∈ B) : Commute (u*w) (ρ b) :=
    (hc b hb).mul_left (by rw [← ht b hb]; exact hwc b)
  have hπ (a : A) : u*w*τ a = π a*(u*w) := by
    rw [mul_assoc,(hwc a).eq,← mul_assoc,hi,mul_assoc]
  apply small_after_rotation B ρ ((unitary _).mul_mem hu hw) hB hπ hchain.inc hchain.full hl
  intro T hT hR hd
  rw [star_mul]
  exact extend_test hchain.maximal hε hbound T hT
    (diagonal_centralizer B ρ τ ht hchain.comm hchain.star_mem hl T hR hd) hd

theorem dense_from_flat (ht : ExtendsOn B ρ τ) (hf : MovingFrames B ρ)
    (hi : InfiniteMultiplicity τ)
    (hlock : ∀ π : Rep A H, ExtendsOn B ρ π → Amplified B ρ π → Lockable B ρ π)
    (hchain : RegularChain B ρ τ D) (hl : UniqueOnDiagonal B ρ τ D)
    (hflat : FlatDiagonal τ D) {e : H} (he : ‖e‖ = 1) : DenseDiagonals B ρ e := by
  intro x y ε hε
  apply (orbit_of_amplifications B ρ hf τ ht hi hlock).mono
  exact fun _ ho => orbit_flat B ρ ht hchain hl hflat ho he x y hε

end PureSW
end