import SWStart.CentralRestriction

/-! A proper inclusion yields a concrete representation in which the corresponding bicommutants also form a proper inclusion.
    A maximal diagonal decomposition for this representation ensures that the smaller bicommutant has no nontrivial central projections. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (π : Rep (A × A) H)

theorem outside_bicommutant {x : H} (h : ∀ b ∈ B, vectorFunctional π x (b,-b) = 0)
    {a : A} (ha : vectorFunctional π x (a,-a) ≠ 0) :
    ¬ DoubleCommutes (commonImage B π) (π (a,a)) := by
  intro hd
  let u : A × A := (1,-1)
  let f (w : Two H) := ⟪x,π u w.fst⟫_ℂ
  have hc : Continuous f :=
    continuous_const.inner ((π u).continuous.comp (WithLp.fstL 2 ℂ H H).continuous)
  have hi : (twoOrbit (commonImage B π) (pairVec x 0) : Set (Two H)) ⊆ {w | f w = 0} := by
    rintro _ ⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    change ⟪x,π u (π (b,b) x)⟫_ℂ = 0
    rw [← mul_apply_eq_comp,← map_mul,show u*(b,b) = (b,-b) by ext <;> simp [u]]
    exact h b hb
  have hv := closure_minimal hi (isClosed_eq hc continuous_const)
    (show doubleOp (π (a,a)) (pairVec x 0) ∈ closure (twoOrbit (commonImage B π)
      (pairVec x 0) : Set (Two H)) from in_twoOrbit_closure hd _)
  change ⟪x,π u (π (a,a) x)⟫_ℂ = 0 at hv
  rw [← mul_apply_eq_comp,← map_mul,show u*(a,a) = (a,-a) by ext <;> simp [u]] at hv
  exact ha hv

def ProperRestriction (σ : Rep A H) : Prop :=
  ∃ a, ¬ DoubleCommutes (B.map σ) (σ a)

theorem strict_restriction [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hn : B ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (σ : Rep A K) (e : K),
      ‖e‖ = 1 ∧ ProperRestriction B σ ∧
      (SpectralDiagonal σ → NoCentralProjections (B.map σ)) := by
  obtain ⟨K,_,_,_,_,τ,e,he,_,hb,⟨a,ha⟩,hf⟩ := centered_pair B hsep hn
  let σ := τ.comp (diagHom A)
  have heq : B.map σ = commonImage B τ := by
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,⟨b,hb,rfl⟩,rfl⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,rfl⟩
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,σ,e,he,⟨a,?_⟩,?_⟩
  · rw [heq]
    exact outside_bicommutant B τ hb ha
  · rw [heq]
    exact hf

theorem changed_by_unitary {σ : Rep A H} (hs : ProperRestriction B σ) :
    ∃ ρ : Rep A H, ExtendsOn B σ ρ ∧ OrbitMember B σ σ ρ ∧ ρ ≠ σ := by
  obtain ⟨a,ha⟩ := hs
  let S : Set (H →L[ℂ] H) := B.map σ
  let C := StarSubalgebra.centralizer ℂ S
  let _ : IsClosed (C : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  have he : ∃ U : unitary C, ¬ Commute U.val.val (σ a) := by
    by_contra! h
    apply ha
    intro T ht
    have hm : T ∈ C := by
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      exact fun x hx => ⟨(ht _ hx).eq.symm,(ht _ (star_mem (show x ∈ B.map σ from hx))).eq.symm⟩
    exact commute_of_commute_unitaries C (σ a) h ⟨T,hm⟩
  obtain ⟨U,hU⟩ := he
  let u := U.val.val
  have hu : u ∈ unitary (H →L[ℂ] H) := unitary_in_ambient U
  have hc (b : A) (hb : b ∈ B) : Commute u (σ b) :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp U.val.property _ ⟨b,hb,rfl⟩).1.symm
  let ρ := conjugateRep σ u hu
  have hi (b) : u * σ b = ρ b * u := by
    change u * σ b = u * σ b * star u * u
    rw [mul_assoc,hu.1,mul_one]
  refine ⟨ρ,fun b hb => conjugate_fixed σ hu (hc b hb),⟨u,hu,hc,hi⟩,?_⟩
  intro h
  apply hU
  have hx := hi a
  rwa [h] at hx

theorem nontrivial_extensions {σ : Rep A H} (hs : ProperRestriction B σ) :
    Nontrivial (Xset B σ) := by
  obtain ⟨ρ,hρ,_,hn⟩ := changed_by_unitary B hs
  obtain ⟨z,hz⟩ := extRep_surjective B σ ρ hρ
  obtain ⟨w,hw⟩ := extRep_surjective B σ σ (fun _ _ => rfl)
  exact ⟨z,w,fun h => hn (hz.symm.trans ((congrArg (extRep B σ) h).trans hw))⟩

end PureSW
end