import SWStart.FactorRepresentation

/-! Show that the absence of nontrivial central projections forces the center to consist of scalars, then relate this to the subsequent existence problem. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def FactorImage (C : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ T : H →L[ℂ] H, (∀ a ∈ C, Commute T a) → DoubleCommutes C T → ∃ z : ℂ, T = z • 1

theorem factor_of_projections {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : NoCentralProjections C) {e : H} (he : ‖e‖ = 1) : FactorImage C := by
  intro T hc hd
  let S := (C : Set (H →L[ℂ] H)) ∪ {x | ∀ a ∈ C, Commute x a}
  have hs : ∀ a ∈ S, star a ∈ S := by
    rintro a (ha|ha)
    · exact Or.inl (star_mem (show a ∈ C from ha))
    · right
      intro b hb
      have hh := congrArg star (ha _ (star_mem hb)).eq
      rw [star_mul,star_mul,star_star] at hh
      exact hh.symm
  have hcomm (Z : H →L[ℂ] H) : Commute Z T := by
    apply commute_of_projections S hs
    · intro p hp hi hp'
      rcases h p hp hi (fun a ha => hp' _ (Or.inl ha))
        (fun x hx => (hp' _ (Or.inr hx)).symm) with rfl|rfl
      · exact Commute.zero_right _
      · exact Commute.one_right _
    · rintro x (hx|hx)
      · exact hc _ hx
      · exact (hd _ hx).symm
  refine ⟨⟪e,T e⟫_ℂ,ContinuousLinearMap.ext fun x => ?_⟩
  let R := (innerSL ℂ e).smulRight x
  have hR : R e = x := by
    change ⟪e,e⟫_ℂ • x = x
    rw [inner_self_eq_norm_sq_to_K,he]
    simp
  have h' : R (T e) = T (R e) := DFunLike.congr_fun (hcomm R).eq e
  rw [hR] at h'
  exact h'.symm

/-- A proper inclusion yields a concrete factor representation of B and a proper extension. -/
theorem proper_factor [SeparableSpace A]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hn : B ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (σ : Rep A K) (e : K),
      ‖e‖ = 1 ∧ ProperRestriction B σ ∧ FactorImage (B.map σ) ∧ Nontrivial (Xset B σ) := by
  obtain ⟨K,_,_,_,_,σ,e,he,hs,hc,hnon⟩ := proper_factor_representation B hsep hn
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,σ,e,he,hs,
    factor_of_projections hc he,hnon⟩

/-- The amplification hypothesis for factor representations is required only for the concrete proper factor restriction already obtained. -/
def AmplifiedFactorStep : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A → SeparatesOn (B : Set A) (pureStates A) →
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (σ : Rep A K) (x : K),
    ‖x‖ = 1 → ProperRestriction B σ → FactorImage (B.map σ) → Nontrivial (Xset B σ) →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (τ : Rep A H) (e : H),
      ‖e‖ = 1 ∧ ShiftModel τ ∧ DisjointSupply B τ ∧ ProductDiagonals B τ ∧ BaseFlatness B τ

theorem factor_data_of_amplified_step (h : AmplifiedFactorStep.{u}) : FactorData.{u} := by
  intro A _ B hB hA hsep hn
  let _ : SeparableSpace A := hA
  let _ : IsClosed (B : Set A) := hB
  obtain ⟨K,_,_,_,_,σ,e,he,hs,hc,hx⟩ := proper_factor B hsep hn
  exact h A B hB hA hsep K σ e he hs hc hx

theorem core_of_amplified_step (h : AmplifiedFactorStep.{u}) : SeparableCase.{u} :=
  core_of_factor_data (factor_data_of_amplified_step h)

theorem main_of_amplified_step (h : AmplifiedFactorStep.{u}) : MainStatement.{u} :=
  main_of_core (core_of_amplified_step h)

theorem local_of_amplified_step (h : AmplifiedFactorStep.{u}) : LocalStatement.{u} :=
  local_of_core (core_of_amplified_step h)

end PureSW
end