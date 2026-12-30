import SWStart.AllPoints

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]

theorem approximate_pure_action (hsep : SeparatesOn (B : Set A) (pureStates A))
    {f : A →L[ℂ] ℂ} (hf : restrictState B f ∈ pureStates B) (he : f ∈ states A)
    (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, (f (star (a-b.val)*(a-b.val))).re < ε := by
  obtain ⟨g,hg,hg'⟩ := pure_extension B _ hf
  have hf' : f ∈ pureStates A := by
    have heq := unique_extension B hsep hf he hg.1 (fun _ => rfl) hg'
    rwa [heq]
  obtain ⟨K,_,_,_,π,v,he,hd⟩ := cyclic_representation hf'.1
  subst f
  have hi := irreducible_restriction π B hsep (scalar_of_pure_vector π hd hf')
  let τ : Rep B K := π.comp B.subtype
  have ht : ScalarCommutant τ univ := by
    intro T hT
    exact hi T (fun b hb => hT ⟨b,hb⟩ (mem_univ _))
  have hv : ‖v‖ = 1 := by
    have h := (vectorFunctional_norm π v).symm.trans hf'.1.1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

  have h := cyclic_of_scalar τ ht (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  obtain ⟨b,hb⟩ := h.exists_dist_lt (π a v) (Real.sqrt_pos.mpr hε)
  refine ⟨b,?_⟩
  rw [← cyclic_norm]
  change ‖π (a-b.val) v‖^2 < ε
  rw [map_sub,sub_apply,← dist_eq_norm]
  exact (Real.lt_sqrt dist_nonneg).mp hb

variable [SeparableSpace A]

theorem approximation_cover (hsep : SeparatesOn (B : Set A) (pureStates A))
    (a : A) {ε : ℝ} (hε : 0 < ε) (K : ℕ → Finset (B × ℂ)) :
    ∃ s : Finset ℕ, ∀ f ∈ states A,
      (∀ b : B, ε ≤ (f (star (a-b.val)*(a-b.val))).re) →
      ∃ n ∈ s, ∀ p ∈ K n, 1 < (restrictState B f (probeAt n p)).re * weightAt n := by
  let X : Set (A → ℂ) := pointStates A ∩ {f | ∀ b : B, ε ≤ (f (star (a-b.val)*(a-b.val))).re}
  have hx : IsCompact X := by
    apply pointStates_compact.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_apply _))
  let O (n : ℕ) : Set (A → ℂ) :=
    {q | ∀ p : ↥(K n), 1 < (q (probeAt n p.val : B)).re * weightAt n}
  have ho (n : ℕ) : IsOpen (O n) := by
    simp only [O,Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro p
    exact isOpen_lt continuous_const
      ((Complex.continuous_re.comp (continuous_apply _)).mul continuous_const)
  have hi : X ⊆ ⋃ n, O n := by
    rintro _ ⟨⟨f,hf,rfl⟩,hd⟩
    by_contra hn
    have hp : restrictState B f ∈ pureStates B := by
      apply pure_from_probes (restrict_mem_states B hf)
      intro i k
      let n := Nat.pair i k
      have hno : ¬ ∀ p : ↥(K n), 1 < (restrictState B f (probeAt n p.val)).re * weightAt n :=
        fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
      obtain ⟨p,hp⟩ := not_forall.mp hno
      have hl := (le_div_iff₀ (weight_pos n)).mpr (le_of_not_gt hp)
      exact ⟨p.val.1,p.val.2,by simpa only [n,probeAt,weightAt,Nat.unpair_pair] using hl⟩

    obtain ⟨b,hb⟩ := approximate_pure_action B hsep hp hf a hε
    exact (not_le.mpr hb) (hd b)
  obtain ⟨s,hs⟩ := hx.elim_finite_subcover O ho hi
  refine ⟨s,fun f hf hd => ?_⟩
  have h : (fun x => f x) ∈ X := ⟨⟨f,hf,rfl⟩,hd⟩
  obtain ⟨n,hn,ho'⟩ := mem_iUnion₂.mp (hs h)
  exact ⟨n,hn,fun p hp => ho' ⟨p,hp⟩⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem slack_estimate (p : Envelope B τ) (a : A) (b : B) (x : H) :
    slack B τ p a x ≤ (limitFunctional B τ p x (star (a-b.val)*(a-b.val))).re := by
  have he : momentGap B τ p a x (τ b x) = (limitFunctional B τ p x
      (star (a-b.val)*(a-b.val))).re := by
    apply closure_minimal (s := Xset B τ) _
      (isClosed_eq (momentGap_cont B τ a x (τ b x))
        (Complex.continuous_re.comp (observe_cont B τ (star (a-b.val)*(a-b.val)) x x)))
      (dense_Xset B τ p)
    rintro q hq
    change momentGap B τ q a x (τ b x) = (⟪x,observe B τ q (star (a-b.val)*(a-b.val)) x⟫_ℂ).re
    rw [momentGap_eq,slack_of_rep B τ hq,zero_add]
    obtain ⟨π,he',he⟩ := hq
    unfold observe
    rw [he,he,← he' _ b.property]
    change _ = (vectorFunctional π x (star (a-b.val)*(a-b.val))).re
    rw [← cyclic_norm]
    change _ = ‖π (a-b.val) x‖^2
    rw [map_sub,sub_apply]
  rw [← he,momentGap_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [IsClosed (B : Set A)] [SeparableSpace A]

theorem weighted_slack (hsep : SeparatesOn (B : Set A) (pureStates A))
    (p : Envelope B τ) (a : A) {ε : ℝ} (hε : 0 < ε) (K : ℕ → Finset (B × ℂ)) :
    ∃ s : Finset ℕ, ∀ (x : H) (q : ℕ → B × ℂ), (∀ n ∈ s, q n ∈ K n) →
      slack B τ p a x ≤ ε * ‖x‖^2 +
        ‖a‖^2 * ∑ n ∈ s, (vectorFunctional (τ.comp B.subtype) x (probeAt n (q n))).re * weightAt n := by
  obtain ⟨s,hs⟩ := approximation_cover B hsep a hε K
  refine ⟨s,fun x q hq => ?_⟩
  by_cases hx : x = 0
  · subst x
    simp [slack,vector_at]
  let w := ‖x‖^2
  have hw : 0 < w := pow_pos (norm_pos_iff.mpr hx) _
  let f := w⁻¹ • limitFunctional B τ p x
  have hf : f ∈ states A := limit_state B τ p hx
  have heq (b : B) : w • restrictState B f b = vectorFunctional (τ.comp B.subtype) x b := by
    change w • (w⁻¹ • (⟪x,observe B τ p b x⟫_ℂ)) = ⟪x,τ b x⟫_ℂ
    rw [smul_inv_smul₀ hw.ne',observe_restrict B τ p _ b.property]
  let v (n : ℕ) := (vectorFunctional (τ.comp B.subtype) x (probeAt n (q n))).re * weightAt n
  have hv (n : ℕ) : v n = w * ((restrictState B f (probeAt n (q n))).re * weightAt n) := by
    unfold v
    rw [← heq,Complex.smul_re,smul_eq_mul,mul_assoc]
  have hn (n : ℕ) (_ : n ∈ s) : 0 ≤ v n := by
    rw [hv]
    exact mul_nonneg hw.le (mul_nonneg (probe_bounds (restrict_mem_states B hf) _ _ _).1 (weight_pos n).le)
  rcases le_total (slack B τ p a x) (ε*w) with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg hn)))
  have hd (b : B) : ε ≤ (f (star (a-b.val)*(a-b.val))).re := by
    unfold f
    rw [smul_apply,Complex.smul_re,smul_eq_mul,le_inv_mul_iff₀ hw,mul_comm]
    exact h.trans (slack_estimate B τ p a b x)
  obtain ⟨n,hns,hn'⟩ := hs f hf hd
  have hs' : w ≤ ∑ i ∈ s, v i := by
    apply le_trans _ (Finset.single_le_sum hn hns)
    rw [hv]
    exact le_mul_of_one_le_right hw.le (hn' _ (hq n hns)).le
  have hu : slack B τ p a x ≤ ‖a‖^2*w := by
    unfold slack
    refine (sub_le_self _ (sq_nonneg _)).trans ((Complex.re_le_norm _).trans ?_)
    apply (norm_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left (observe_bound B τ p _ _) (norm_nonneg x)).trans
    rw [CStarRing.norm_star_mul_self]
    unfold w
    exact le_of_eq (by ring)
  exact (hu.trans (mul_le_mul_of_nonneg_left hs' (sq_nonneg _))).trans
    (le_add_of_nonneg_left (mul_nonneg hε.le hw.le))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)
variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H}
    {D : ℕ → Set (H →L[ℂ] H)}

omit [IsClosed (B : Set A)] in
theorem partition_slack (p : Envelope B τ) (a : A) (x : H)
    {k : ℕ} {Q : Fin k → H →L[ℂ] H} (hq : Partition Q)
    (hc : ∀ i b, Commute (Q i) (observe B τ p b)) :
    ∑ i, slack B τ p a (Q i x) = slack B τ p a x := by
  have he (i) : observe B τ p a (Q i x) = Q i (observe B τ p a x) :=
    DFunLike.congr_fun (hc i a).eq.symm x
  simp only [slack,he,Finset.sum_sub_distrib,partition_energy hq,← Complex.re_sum,
    partition_form hq _ (fun i => hc i _)]

set_option maxHeartbeats 520000 in
theorem resolved_slack [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hp : ∀ n, Partition (P n)) (hr : Resolves (τ.comp B.subtype) P)
    (p : Envelope B τ) (hc : ∀ n i a, Commute (P n i) (observe B τ p a))
    (a : A) (x : H) : slack B τ p a x = 0 := by
  let π := τ.comp B.subtype
  apply small_of_each_budget (c := ‖x‖^2 + ‖a‖^2 * 2) (slack_nonneg B τ p a x)
  intro ε hε
  let d (k : ℕ) := ε * (1/(2:ℝ))^k / weightAt k
  have hd' (k : ℕ) : 0 < d k := div_pos (by positivity) (weight_pos k)
  choose K hK using fun k => hr x (denseSeq B (Nat.unpair k).1) _ (hd' k)
  obtain ⟨s,hs⟩ := weighted_slack B τ hsep p a hε K
  obtain ⟨n,hn⟩ := ((eventually_all_finset s).mpr (fun k _ => hK k)).exists
  choose! q hq hsum using hn
  let E (i : Fin (m n)) (k : ℕ) :=
    (vectorFunctional π (P n i x) (probeAt k (q k i))).re * weightAt k
  have htotal : ∑ i, ∑ k ∈ s, E i k ≤ ε * 2 := by
    rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (budget_sum s) hε.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [E,← Finset.sum_mul]
    exact (le_div_iff₀ (weight_pos k)).mp (hsum k hk)
  rw [← partition_slack B τ p a x (hp n) (hc n)]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    hs (P n i x) (fun k => q k i) (fun k hk => hq k hk i)))
  change (∑ i, (ε * ‖P n i x‖^2 + ‖a‖^2 * ∑ k ∈ s, E i k)) ≤ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,partition_energy (hp n),← Finset.mul_sum]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left htotal (by positivity))
    (ε * ‖x‖^2)).trans (by apply le_of_eq; ring)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)
variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → H →L[ℂ] H}
    {D : ℕ → Set (H →L[ℂ] H)}

theorem layer_nonempty (hshift : ShiftModel τ) {k : ℕ} {Q : Fin k → H →L[ℂ] H}
    (hp : Partition Q) (hc : ∀ i, ∀ b ∈ B, Commute (Q i) (τ b))
    {S : Set (H →L[ℂ] H)} (hs : S ⊆ (Submodule.span ℂ (range Q) : Set (H →L[ℂ] H))) :
    (diagonalSlice B τ S).Nonempty := by
  by_contra h
  have he : diagonalSlice B τ S ⊆ ∅ := fun p hp' => (h ⟨p,hp'⟩).elim
  obtain ⟨L,hL,hF,ht⟩ := approx_full B τ hshift hp hc
  obtain ⟨n,hn⟩ := (stable_neighborhood B τ hp hL ht isOpen_empty hs he).exists
  obtain ⟨l,v,hv,hb,hspan⟩ := hF n
  let π := sumRep hv (fun _ => τ)
  have hπ : ExtendsOn B τ π :=
    fun b hb' => sumRep_fixed hv _ _ _ (fun i => rfl) (fun i => hb i b hb')
  obtain ⟨w,hw⟩ := extRep_surjective B τ π hπ
  apply hn w
  intro d hd a
  rw [hw]
  apply Commute.symm
  apply commute_span _ d (hspan hd)
  rintro _ ⟨i,rfl⟩
  exact (range_projection_commutes hv (fun _ => τ) i a).symm

theorem extension_on_levels [IsClosed (B : Set A)] [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hshift : ShiftModel τ) (hm : Monotone D) (hp : Levels D P)
    (hc : ∀ n, ∀ d ∈ D n, ∀ b ∈ B, Commute d (τ b))
    (hmax : Determining (τ.comp B.subtype) D) :
    ∃ π : Rep A H, ExtendsOn B τ π ∧ ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a) := by
  let _ := compact_envelope B τ
  let X (n : ℕ) := diagonalSlice B τ (D n)
  have hn (n) : (X n).Nonempty :=
    layer_nonempty B τ hshift (hp.part n) (fun i => hc n _ (hp.mem n i)) (hp.span n)
  have hi (n : ℕ) : X (n+1) ⊆ X n :=
    fun _ h d hd => h d (hm (Nat.le_succ n) hd)
  have hcl (n : ℕ) : IsClosed (X n) := diagonalSlice_closed B τ _
  obtain ⟨p,hp'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    X hi hn (hcl 0).isCompact hcl
  have hpd : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (observe B τ p a) := mem_iInter.mp hp'
  have hpc (n i) (b : B) : Commute (P n i) ((τ.comp B.subtype) b) :=
    hc n _ (hp.mem n i) b b.property
  have hr := resolution_of_maximal (refining_of_levels hp hm) hpc hmax hp.span
  have hex := (mem_Xset_iff B τ p).mpr
    (resolved_slack B τ hsep hp.part hr p (fun n i => hpd n _ (hp.mem n i)))
  let z : Xset B τ := ⟨p,hex⟩
  refine ⟨extRep B τ z,extRep_fix B τ z,fun n d hd a => ?_⟩
  rw [extRep_eq]
  exact hpd n d hd a

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)

/-- Test only the commutant of the restricted representation, without choosing an extension to A or a point of continuity in advance. -/
def RestrictionFamily (x : H) : Prop :=
  ∃ F : Set (H →L[ℂ] H), ReducingFamily (τ.comp B.subtype) F ∧
    (∀ p, star p = p → p*p = p → (∀ b ∈ B, Commute p (τ b)) →
      (∀ q ∈ F, Commute p q) → p ∈ F) ∧ ∀ p ∈ F, CentralizesAt B τ x p

theorem extension_of_family [SeparableSpace A] [SeparableSpace H]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {x : H} (h : RestrictionFamily B τ x) :
    ∃ π : Rep A H, ExtendsOn B τ π ∧ CentralizingDiagonal B τ π x := by
  let σ := τ.comp B.subtype
  have h' : CentralizingFamily ⊤ σ σ x := by
    obtain ⟨F,hF,hm,hx⟩ := h
    refine ⟨F,hF,fun p hs he hc => hm p hs he (fun b hb => hc ⟨b,hb⟩),?_⟩
    intro p hp T ht
    apply hx p hp
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact commutant_iff.mp ht _ ⟨(⟨b,hb⟩ : B),by trivial,rfl⟩
  obtain ⟨D,hm,hc,hd,m,P,hp,hx⟩ := diagonal_of_family ⊤ σ h'
  obtain ⟨π,he,hπ⟩ := extension_on_levels B τ hsep hshift hm hp
    (fun n d h b hb => hc n d h ⟨b,hb⟩) hd
  refine ⟨π,he,D,hm,hπ,?_,m,P,hp,?_⟩
  · intro T Z ht
    apply hd T Z
    intro b
    change Commute T (τ b)
    rw [← he _ b.property]
    exact ht _
  · intro n i T ht
    apply hx n i
    apply commutant_iff.mpr
    rintro _ ⟨b,_,rfl⟩
    exact commutant_iff.mp ht _ ⟨b.val,b.property,rfl⟩

theorem exclude_restriction_family (hin : FactorInputs B τ) {x : Copies H} (hx : ‖x‖ = 1) :
    ¬ RestrictionFamily B (copiesRep τ) x := by
  have hA := hin.2.1
  have hH := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  intro h
  obtain ⟨π,he,hπ⟩ := extension_of_family B _ hin.2.2.1 (copies_shift_model τ) h
  obtain ⟨z,rfl⟩ := extRep_surjective B _ π he
  exact exclude_centralizing_diagonal B _ hin.2.2.1 (copies_factor B hin.2.2.2.2.2.2.1)
    (proper_copies B τ hin.2.2.2.2.2.1) hx (z := z)
    (every_extension_continuous B τ hin x).continuousAt hπ

end PureSW
end