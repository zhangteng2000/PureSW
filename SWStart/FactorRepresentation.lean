import SWStart.ProjectionCommute
import SWStart.MaximalFamily
import SWStart.CutStages

/-! Construct a decomposition by commuting projections on a separable Hilbert space and remove the auxiliary hypothesis
    from the assertion that the common restriction has no nontrivial central projections. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectral_diagonal [SeparableSpace H] (π : Rep A H) : SpectralDiagonal π := by
  obtain ⟨F,hne,hF,hm⟩ := maximal_projections π
  obtain ⟨q,hq,hc⟩ := countable_projections hne (fun p hp => (hF p hp).1)
  let S := range π ∪ F
  have hi (n : ℕ) : q n ∈ S := Or.inr (hq n)
  have hr (n : ℕ) : star (q n) = q n ∧ q n*q n = q n ∧ ∀ a ∈ S, Commute (q n) a := by
    obtain ⟨hs,he,hπ,hf⟩ := hF _ (hq n)
    refine ⟨hs,he,?_⟩
    rintro _ (⟨a,rfl⟩|hf')
    · exact hπ a
    · exact hf _ hf'
  obtain ⟨D,m,P,hp,hmono,he,hd,hred⟩ := levels_containing q hi hr
  refine ⟨D,hmono,fun n d h a => hred n d h _ (Or.inl (mem_range_self a)),hd,?_,
    m,P,hp⟩
  intro T Z ht hT hZ
  have hc' (X : H →L[ℂ] H) (hx : ∀ n, ∀ d ∈ D n, Commute X d) :
      ∀ p ∈ F, Commute X p := hc X (fun n => hx _ _ (he n))
  apply Commute.symm
  apply commute_of_projections S
  · rintro _ (⟨a,rfl⟩|h)
    · exact Or.inl ⟨star a,map_star π a⟩
    · rw [(hF _ h).1]
      exact Or.inr h
  · intro p hs he h
    exact hc' Z hZ p (hm _ hs he (fun a => h _ (Or.inl (mem_range_self a)))
      (fun _ hn => h _ (Or.inr hn)))
  · rintro _ (⟨a,rfl⟩|h)
    · exact ht a
    · exact hc' T hT _ h

theorem central_restriction [SeparableSpace A] [SeparableSpace H]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (π : Rep A H) {T : H →L[ℂ] H}
    (hc : ∀ b ∈ B, Commute T (π b)) (ht : DoubleCommutes (B.map π) T) :
    ∀ a, Commute T (π a) := by
  obtain ⟨D,hm,hcom,hstar,hmax,m,P,hP⟩ := spectral_diagonal π
  have he : ExtendsOn B π π := fun _ _ => rfl
  have hu := unique_of_determining B π hsep he hm hcom hmax hP
  apply diagonal_centralizer B π π he hcom hstar hu T hc
  intro n d hd
  refine (ht d ?_).symm
  rintro _ ⟨b,_,rfl⟩
  exact hcom n d hd b

/-- A concrete proper inclusion. The smaller bicommutant has no nontrivial central projections,
    and the extension space of the representation contains at least two distinct points. -/
theorem proper_factor_representation [SeparableSpace A]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hn : B ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (σ : Rep A K) (e : K),
      ‖e‖ = 1 ∧ ProperRestriction B σ ∧ NoCentralProjections (B.map σ) ∧
      Nontrivial (Xset B σ) := by
  obtain ⟨K,_,_,_,_,σ,e,he,hs,hc⟩ := strict_restriction B hsep hn
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,σ,e,he,hs,
    hc (spectral_diagonal σ),nontrivial_extensions B hs⟩

end PureSW
end