import SWStart.CommonCenter

/-! For two distinct states agreeing on B, choose a cyclic representation satisfying an extremality condition.
    If its diagonal restriction admits a maximal abelian decomposition by projections, the bicommutant of the common image has no nontrivial central projections. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def SpectralDiagonal (σ : Rep A H) : Prop :=
  ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧
    (∀ n, ∀ d ∈ D n, ∀ a, Commute d (σ a)) ∧
    (∀ n, ∀ d ∈ D n, star d ∈ D n) ∧ Determining σ D ∧ HasLevels D

variable (B : StarSubalgebra ℂ A) (π : Rep (A × A) H)

theorem center_through_diag [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hd : SpectralDiagonal (π.comp (diagHom A)))
    {p : H →L[ℂ] H} (hp : DoubleCommutes (commonImage B π) p)
    (hc : ∀ t ∈ commonImage B π, Commute p t) :
    ∀ t, Commute p (π t) := by
  let σ := π.comp (diagHom A)
  have he : ExtendsOn B σ σ := fun _ _ => rfl
  obtain ⟨D,hm,hcom,hstar,hmax,m,P,hP⟩ := hd
  have hu := unique_of_determining B σ hsep he hm hcom hmax hP
  have hb (b : A) (hb : b ∈ B) : Commute p (σ b) :=
    hc _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
  have hD (n : ℕ) (d : H →L[ℂ] H) (hd : d ∈ D n) : Commute p d := by
    refine (hp d ?_).symm
    rintro _ ⟨_,⟨b,_,rfl⟩,rfl⟩
    exact hcom n d hd b
  have hall := diagonal_centralizer B σ σ he hcom hstar hu p hb hD
  have hp' (z : A × A) (hz : ∀ b : A, z * (b,b) = (b,b) * z) : Commute p (π z) := by
    refine (hp _ ?_).symm
    rintro _ ⟨_,⟨b,_,rfl⟩,rfl⟩
    change π z * π (b,b) = π (b,b) * π z
    rw [← map_mul,← map_mul,hz]
  rintro ⟨a,b⟩
  have hz : (a,b) = (a,a) * ((1,0) : A × A) + (b,b) * (0,1) := by ext <;> simp
  rw [hz,map_add,map_mul,map_mul]
  exact ((hall a).mul_right (hp' _ (by intro; ext <;> simp))).add_right
    ((hall b).mul_right (hp' _ (by intro; ext <;> simp)))

theorem centered_pair [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hn : B ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (τ : Rep (A × A) K) (v : K),
      ‖v‖ = 1 ∧ DenseRange (cyclicMap τ v) ∧
      (∀ b ∈ B, vectorFunctional τ v (b,-b) = 0) ∧
      (∃ a : A, vectorFunctional τ v (a,-a) ≠ 0) ∧
      (SpectralDiagonal (τ.comp (diagHom A)) → NoCentralProjections (commonImage B τ)) := by
  obtain ⟨F,hF,he,a,ha⟩ := extreme_balanced B (by assumption) hn
  obtain ⟨K,_,_,_,τ,v,hv,hd⟩ := cyclic_representation hF
  subst F
  have hcont : Continuous (cyclicMap τ v) := by
    let T := (cyclicMap τ v).mkContinuous ‖v‖ (by
      intro x
      rw [mul_comm]
      exact ((τ x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le τ x) (norm_nonneg _)))
    exact T.continuous
  have hnorm : ‖v‖ = 1 := by
    have h := (vectorFunctional_norm τ v).symm.trans hF.1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  refine ⟨K,inferInstance,inferInstance,inferInstance,hd.separableSpace hcont,τ,v,hnorm,hd,
    fun b hb => he.1.2 ⟨b,hb⟩,⟨a,ha⟩,?_⟩
  intro hdiag p hs hi hc hp
  exact balanced_projection B τ hd hF he hs hi (center_through_diag B τ hsep hdiag hp hc) hp

end PureSW
end