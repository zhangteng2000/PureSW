import SWStart.AtomicCorner
import SWStart.FullSupport

/-! Under proper inclusion the smaller factor is diffuse. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] [SeparableSpace A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]

def DiffuseImage (C : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ p, ¬ AtomicCorner C p

theorem unique_at_atom (hsep : SeparatesOn (B : Set A) (pureStates A))
    {σ ρ : Rep A H} (hf : FactorImage (B.map σ)) {p : H →L[ℂ] H}
    (hp : AtomicCorner (B.map σ) p) (he : ExtendsOn B σ ρ) : ρ = σ := by
  apply DFunLike.ext
  intro a
  apply Eq.symm
  apply sub_eq_zero.mp
  apply compression_separates hf hp.belong hp.self hp.nonzero
  rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  have h := atomic_compression B σ hsep hp he (b*a*c)
  rw [map_mul,map_mul,map_mul,map_mul,he b hb,he c hc] at h
  rw [mul_sub,sub_mul,sub_mul,sub_eq_zero]
  simpa only [mul_assoc] using! h

theorem diffuse_of_proper (hsep : SeparatesOn (B : Set A) (pureStates A))
    {σ : Rep A H} (hf : FactorImage (B.map σ)) (hs : ProperRestriction B σ) :
    DiffuseImage (B.map σ) := by
  intro p hp
  obtain ⟨ρ,he,_,hn⟩ := changed_by_unitary B hs
  exact hn (unique_at_atom B hsep hf hp he)

theorem proper_diffuse_factor (hsep : SeparatesOn (B : Set A) (pureStates A)) (hn : B ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (σ : Rep A K) (e : K),
      ‖e‖ = 1 ∧ ProperRestriction B σ ∧ FactorImage (B.map σ) ∧
      DiffuseImage (B.map σ) ∧ Nontrivial (Xset B σ) := by
  obtain ⟨K,_,_,_,_,σ,e,he,hs,hc,ht⟩ := proper_factor B hsep hn
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,σ,e,he,hs,hc,
    diffuse_of_proper B hsep hc hs,ht⟩

end PureSW
end