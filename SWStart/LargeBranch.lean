import SWStart.AdaptedApprox

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem maximal_over {π : Rep A H} {G : Set (H →L[ℂ] H)} (hg : ReducingFamily π G) :
    ∃ F : Set (H →L[ℂ] H), G ⊆ F ∧ F.Nonempty ∧ ReducingFamily π F ∧
      ∀ p, star p = p → p*p = p → (∀ a, Commute p (π a)) →
        (∀ q ∈ F, Commute p q) → p ∈ F := by
  let M := {F | ReducingFamily π F}
  have hup (c : Set (Set (H →L[ℂ] H))) (h : c ⊆ M) (hc : IsChain (· ⊆ ·) c) :
      ∃ F ∈ M, ∀ D ∈ c, D ⊆ F := by
    refine ⟨⋃₀ c,?_,fun D hD => subset_sUnion_of_mem hD⟩
    intro p hp
    obtain ⟨D,hD,hd⟩ := mem_sUnion.mp hp
    obtain ⟨a,b,d,_⟩ := h hD p hd
    refine ⟨a,b,d,?_⟩
    intro q hq
    obtain ⟨E,hE,he⟩ := mem_sUnion.mp hq
    obtain ⟨L,hL,h1,h2⟩ := hc.directedOn D hD E hE
    exact (h hL p (h1 hd)).2.2.2 q (h2 he)
  obtain ⟨F,hsub,hF,hmax⟩ := zorn_subset_nonempty M (fun c h hc _ => hup c h hc) G hg
  have add (p : H →L[ℂ] H) (hs : star p = p) (hi : p*p = p)
      (hr : ∀ a, Commute p (π a)) (hc : ∀ q ∈ F, Commute p q) : p ∈ F := by
    have h : insert p F ∈ M := by
      rintro t (rfl|ht)
      · refine ⟨hs,hi,hr,?_⟩
        rintro q (rfl|hq)
        · exact Commute.refl _
        · exact hc q hq
      · obtain ⟨a,b,d,e⟩ := hF t ht
        refine ⟨a,b,d,?_⟩
        rintro q (rfl|hq)
        · exact (hc _ ht).symm
        · exact e q hq
    exact hmax h (subset_insert _ _) (mem_insert _ _)
  exact ⟨F,hsub,⟨0,add 0 (star_zero _) (zero_mul _) (fun _ => Commute.zero_left _)
    (fun _ _ => Commute.zero_left _)⟩,hF,add⟩

theorem spectral_over [SeparableSpace H] {π : Rep A H} {G : Set (H →L[ℂ] H)}
    (hg : ReducingFamily π G) :
    ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧
      (∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a)) ∧
      (∀ n, ∀ d ∈ D n, star d ∈ D n) ∧
      (∀ T, (∀ n, ∀ d ∈ D n, Commute T d) → ∀ q ∈ G, Commute T q) ∧
      Determining π D ∧ HasLevels D := by
  obtain ⟨F,hsub,hne,hF,hm⟩ := maximal_over hg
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
  refine ⟨D,hmono,fun n d h a => hred n d h _ (Or.inl (mem_range_self a)),hd,
    fun T ht q h => hc T (fun n => ht _ _ (he n)) _ (hsub h),?_,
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

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H) [SeparableSpace A] [SeparableSpace H]
    [IsClosed (B : Set A)]

theorem dense_balanced (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hshift : ShiftModel τ) (hsup : DisjointSupply B τ)
    {Z : H →L[ℂ] H} (hZ : BothSigns (commutantAlgebra (B.map τ)) Z) (hf : FactorImage (B.map τ))
    {x : H} (hx : x ∈ balancedVec Z) {ε : ℝ} (hε : 0 < ε) :
    Dense (smallCommutant (extRep B τ) (evalSign Z x) ε) := by
  intro z
  apply _root_.mem_closure_iff.mpr
  intro V hv hz
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨D,hm,hc,_,hd,m,P,hp⟩ := spectral_diagonal (extRep B τ z)
  have he : ExtendsOn B τ (extRep B τ z) := extRep_fix B τ z
  have hl := unique_of_determining B τ hsep he hm hc hd hp
  obtain ⟨n,hn⟩ := neighborhood_layer B τ hm hl (z := z) rfl ho hz
  have hb (i : Fin (m n)) (b : A) (h : b ∈ B) : Commute (P n i) (τ b) := by
    rw [← he b h]
    exact hc _ _ (hp.mem n i) b
  obtain ⟨Q,hq,hfull,ht⟩ := approx_full B τ hshift (hp.part n) hb
  obtain ⟨k,hk⟩ := (stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n) (hn n le_rfl)).exists
  obtain ⟨d,v,hv,hc',hle⟩ := hfull k
  have hr (i) : v i ∈ commutantAlgebra (B.map τ) := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hc' i b hb
  obtain ⟨π,hπ,hcuts,F,hF,hs⟩ := adapted_approx hv hr hZ hf hshift hx hε
  obtain ⟨y,hy⟩ := extRep_surjective B τ π hπ
  have hy' : y.val ∈ U := by
    apply hk
    intro d hd a
    rw [hy]
    exact (commute_span (s := cuts v) (fun q hq => (hcuts q hq a).symm) d (hle hd)).symm
  obtain ⟨D,hm,hπ',_,hG,hd,m,P,hp⟩ := spectral_over hF
  have hl := unique_of_determining B τ hsep hπ hm hπ' hd hp
  obtain ⟨N,hN⟩ := neighborhood_layer B τ hm hl hy ho hy'
  have hc (n : ℕ) (d) (h : d ∈ D n) (b : A) (hb : b ∈ B) : Commute d (τ b) := by
    rw [← hπ b hb]
    exact hπ' n d h b
  let K (n : ℕ) := centralizerBall ((τ '' (B : Set A)) ∪ D n)
  have hk (n : ℕ) : IsClosed (K n) := centralizerBall_closed _
  have hdec : Antitone K := by
    intro m n hmn k hkn a ha
    exact hkn a ((union_subset_union (Subset.refl _) (hm hmn)) ha)
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  have hsmall (k : weakBall H) (h : k ∈ ⋂ n, K n) : ‖matrixTest 0 x (Z x) (ballOp k)‖ < ε :=
    by
      rw [matrixTest,inner_zero_left,zero_mul,sub_zero]
      apply hs _ (commutant_iff.mpr ?_) (ballOp_le k)
      · exact hG _ (fun n d hd => (mem_iInter.mp h n) _ (Or.inr hd))
      · rintro _ ⟨b,hb,rfl⟩
        exact (mem_iInter.mp h 0) _ (Or.inl ⟨b,hb,rfl⟩)
  obtain ⟨M,hM⟩ := eventually_small_on_nested K hdec (hk 0).isCompact hk
    _ (matrixTest_continuous 0 x (Z x)) ε hsmall
  let n := max N M
  obtain ⟨Q,hq,hfull,ht⟩ := approx_full B τ hshift (hp.part n)
    (fun i => hc _ _ (hp.mem n i))
  have huv := stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n) (hN n (le_max_left _ _))
  have hst := stable_small B τ (hp.part n) hq ht (hp.span n) (hM n (le_max_right _ _))
  obtain ⟨k,hu,hk⟩ := (huv.and hst).exists
  obtain ⟨w,hw,hc'⟩ := centralBlock_of_supply B τ hsup (hfull k)
  refine ⟨w,hu w hw,?_⟩
  intro T hT ht'
  have hb' := hk T hT (fun b hb => by rw [← extRep_fix B τ w b hb]; exact ht' b) (hc' T ht')

  rw [matrixTest,inner_zero_left,zero_mul,sub_zero] at hb'
  exact hb'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

universe u

theorem has_both_signs {C : StarSubalgebra ℂ (H →L[ℂ] H)} (hf : FactorImage C)
    (hd : DiffuseImage C) {x : H} (hx : ‖x‖ = 1) :
    ∃ p ∈ commutantAlgebra (commutantAlgebra C), star p = p ∧ p*p = p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      BothSigns (commutantAlgebra C) (p+p-1) := by
  let R := commutantAlgebra C
  let P := commutantAlgebra R
  have hn : (1 : H →L[ℂ] H) ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h x
    change x = 0 at he
    simp [he] at hx
  have he : ∃ p ∈ P, star p = p ∧ p*p = p ∧ p ≠ 0 ∧ p ≠ 1 := by
    by_contra! h
    apply hd 1
    refine ⟨star_one _,one_mul _,hn,fun t _ => Commute.one_right _,?_⟩
    intro T ht
    rw [one_mul,mul_one]
    apply hf T _ (fun t h => h T ht)
    intro a ha
    apply commute_of_projections (R : Set (H →L[ℂ] H))
      (fun _ hr => star_mem (show _ ∈ R from hr))
    · intro p hp hi hp'
      by_cases h₀ : p = 0
      · rw [h₀];exact Commute.zero_right _
      rw [h p (commutant_iff.mpr hp') hp hi h₀]
      exact Commute.one_right _
    · exact fun _ hr => (commutant_iff.mp (show _ ∈ R from hr) a ha).symm
  obtain ⟨p,hp,hs,hi,h₀,h₁⟩ := he
  have hq : (1-p)*(1-p) = 1-p := by
    rw [sub_mul,mul_sub p,mul_one,hi,sub_self,one_mul,sub_zero]
  refine ⟨p,hp,hs,hi,h₀,h₁,P.sub_mem (P.add_mem hp hp) P.one_mem,
    by rw [star_sub,star_add,hs,star_one],?_,⟨p,hp,hs,hi,h₀,?_⟩,
    ⟨1-p,P.sub_mem P.one_mem hp,by rw [star_sub,star_one,hs],hq,sub_ne_zero.mpr h₁.symm,?_⟩⟩
  · simp only [star_sub,star_add,hs,star_one,sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,hi]
    abel
  · rw [sub_mul,add_mul,hi,one_mul,add_sub_cancel_right]
  · rw [neg_mul,sub_mul,add_mul,mul_sub p,mul_one,hi,sub_self,zero_add,one_mul,zero_sub,neg_neg]

theorem exclude_supply (B : StarSubalgebra ℂ A) (τ : Rep A H) [SeparableSpace A]
    [SeparableSpace H] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    (hf : FactorImage (B.map τ)) (hp : ProperRestriction B τ)
    {e : H} (he : ‖e‖ = 1) (hsup : DisjointSupply B τ) : False := by
  let _ : BaireSpace (Xset B τ) := Xset_baire B τ
  let _ : Nonempty (Xset B τ) := Xset_nonempty B τ
  obtain ⟨p,hp',hs,hi,h₀,h₁,hZ⟩ := has_both_signs hf (diffuse_of_proper B hsep hf hp) he
  have hc (z : Xset B τ) (T : H →L[ℂ] H) (hT : ∀ a, Commute T (extRep B τ z a)) :
      Commute T p := by
    apply Commute.symm
    apply commutant_iff.mp hp'
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    change Commute T (τ b)
    rw [← extRep_fix B τ z b hb]
    exact hT _
  obtain ⟨z,hz⟩ := sign_point (extRep B τ) p hs hi h₀ h₁ hc (extRep_cont B τ)
    (fun _ hx _ hε => dense_balanced B τ hsep hshift hsup hZ hf hx hε)
  have hn := nonscalar_of_multiplicity B τ τ (fun _ _ => rfl) (model_shifts B τ hshift).1 he
  exact hn (scalar_transfer B τ z (irreducible_restriction (extRep B τ z) B hsep hz))

/-- Excluding families of disjoint extensions forces norm separability of the vector functionals in any obstruction to the main theorem. -/
theorem forced_small (B : StarSubalgebra ℂ A) (σ : Rep A H) (hin : FactorInputs B σ) :
    SmallFiber B σ := by
  by_contra h
  have hsup := large_fiber_disjoint B hin h
  obtain ⟨hB,hA,hsep,hH,⟨x,hx⟩,hp,hf,_⟩ := hin
  let _ : IsClosed (B : Set A) := hB
  let _ : SeparableSpace A := hA
  let _ : SeparableSpace H := hH
  let _ : SeparableSpace (Copies H) := copies_separable
  let _ : SeparableSpace (Copies (Copies H)) := copies_separable
  have he : ‖slot 0 (slot 0 x)‖ = 1 := by rw [LinearIsometry.norm_map,LinearIsometry.norm_map,hx]
  exact exclude_supply B _ hsep (copies_shift_model _) (copies_factor B (copies_factor B hf))
    (proper_copies B _ (proper_copies B _ hp)) he hsup

theorem large_flat_step : LargeFlatStep.{u} := by
  intro A _ B K _ _ _ σ hin h _
  exact (h (forced_small B σ hin)).elim

theorem main_after_large (hr : NoTraceStep.{u}) : MainStatement.{u} :=
  main_after_trace hr large_flat_step

end PureSW
end