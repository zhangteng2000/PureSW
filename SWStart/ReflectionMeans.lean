import SWStart.CyclicShift

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)

theorem vector_norm_tendsto {x : H} {y : ℕ → H} (h : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => vectorFunctional τ (y n)) atTop (𝓝 (vectorFunctional τ x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => vector_perturbation τ
    (NonUnitalStarAlgHom.norm_apply_le _) (y n) x _ _ (fun _ => rfl) (fun _ => rfl))
  simpa using (h.norm.add_const ‖x‖).mul (h.sub (tendsto_const_nhds (x := x))).norm

theorem reflection_distance {x : H} {π ρ : Rep A H} (hπ : ExtendsOn B τ π)
    (hρ : ExtendsOn B τ ρ)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (hi : U*U = 1)
    (hc : ∀ b ∈ B, Commute U (τ b))
    (hU : CentralizesAt B τ x U) :
    dist (vectorFunctional ρ x) (vectorFunctional π x) ≤
      dist (vectorFunctional ρ (U x)) (vectorFunctional π (U x)) := by
  let R := commutantAlgebra (B.map τ)
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let γ : Rep R H := R.subtype
  have hm : U ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hc b hb
  have hs : star U = U := by
    calc
      star U = star U*(U*U) := by rw [hi,mul_one]
      _ = U := by rw [← mul_assoc,hu.1,one_mul]
  have hγ : vectorFunctional γ x = vectorFunctional γ (U x) := by
    ext a : 1
    have hh := hU _ (show a.val*U ∈ R from R.mul_mem a.property hm)
    change ⟪x,a.val x⟫_ℂ = ⟪U x,a.val (U x)⟫_ℂ
    rw [adj_pair,hs,← mul_apply_eq_comp a.val U,hh,mul_apply_eq_comp,← mul_apply_eq_comp U U,
      hi,one_apply_eq_self]
  obtain ⟨Z,_,_,hz₁,hz₂,hcomm⟩ := match_vector γ γ x (U x) hγ
  have hx₁ : Z x = U x := by simpa only [map_one,one_apply_eq_self] using hz₁ 1
  have hx₂ : star Z (U x) = x := by
    simpa only [map_one,one_apply_eq_self,← ContinuousLinearMap.star_eq_adjoint] using hz₂ 1
  have hZ : DoubleCommutes ((⊤ : StarSubalgebra ℂ B).map (τ.comp B.subtype)) Z := by
    intro t ht
    have hm' : t ∈ R := by
      apply commutant_iff.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact ht _ ⟨(⟨b,hb⟩ : B),by trivial,rfl⟩
    exact (show Commute Z t from ContinuousLinearMap.ext (hcomm ⟨t,hm'⟩)).symm
  obtain ⟨b,hb,ht⟩ := approach_unit (τ.comp B.subtype) hZ hx₁ hx₂
  change Tendsto (fun n => τ (b n) x) atTop (𝓝 (U x)) at ht
  have hh : Tendsto (fun n => τ (b n) (U x)) atTop (𝓝 x) := by
    have hv := (U.continuous.tendsto _).comp ht
    rw [← mul_apply_eq_comp,hi,one_apply_eq_self] at hv
    apply hv.congr'
    exact Eventually.of_forall (fun n => DFunLike.congr_fun (hc _ (b n).property).eq x)
  apply le_of_tendsto ((vector_norm_tendsto ρ hh).dist (vector_norm_tendsto π hh))
  apply Eventually.of_forall
  intro n
  have h := sandwich_le (c := (b n : A)) (hb n) (vectorFunctional ρ (U x)) (vectorFunctional π (U x))
  rw [sandwich_vector,sandwich_vector,hρ _ (b n).property,hπ _ (b n).property] at h
  exact h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Maps obtained by iterated midpoints. Retain the representations at the endpoints to recover a representation from the average. -/
inductive Blends (Y : Rep A H → Prop) : (A → H →L[ℂ] H) → Prop where
  | atom (ρ : Rep A H) : Y ρ → Blends Y ρ
  | mid {f g} : Blends Y f → Blends Y g → Blends Y (fun a => (1/2 : ℂ) • (f a+g a))

variable {Y : Rep A H → Prop} {f : A → H →L[ℂ] H}

theorem Blends.properties (h : Blends Y f) :
    (∀ a, ‖f a‖ ≤ ‖a‖) ∧ (∀ a b, f (a+b) = f a + f b) ∧
      (∀ (c : ℂ) a, f (c • a) = c • f a) := by
  induction h with
  | atom ρ => exact ⟨NonUnitalStarAlgHom.norm_apply_le ρ,map_add ρ,map_smul ρ⟩
  | @mid f g _ _ ih jh =>
    refine ⟨fun a => ?_,fun a b => ?_,fun c a => ?_⟩
    · rw [norm_smul]
      norm_num
      linarith [ih.1 a,jh.1 a,norm_add_le (f a) (g a)]
    · dsimp only
      rw [ih.2.1,jh.2.1,add_add_add_comm,smul_add]
    · dsimp only
      rw [ih.2.2,jh.2.2,← smul_add,smul_comm]

theorem Blends.agree (h : Blends Y f) (B : StarSubalgebra ℂ A) (τ : Rep A H)
    (he : ∀ ρ, Y ρ → ExtendsOn B τ ρ) : ∀ b ∈ B, f b = τ b := by
  intro b hb
  induction h with
  | atom ρ h => exact he _ h b hb
  | mid _ _ ih jh =>
    dsimp only
    rw [ih,jh,← two_smul ℂ,smul_smul]
    norm_num

theorem Blends.reflect (h : Blends Y f)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H))
    (hY : ∀ ρ, Y ρ → Y (conjugateRep ρ U hu)) :
    Blends Y (fun a => U*f a*star U) := by
  induction h with
  | atom ρ h => exact .atom _ (hY ρ h)
  | mid _ _ ih jh =>
    simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    exact .mid ih jh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {Y : Rep A H → Prop} {m : ℕ} {p : Fin m → H →L[ℂ] H}

theorem blend_partition (hp : Partition p) (h₀ : ∃ ρ, Y ρ)
    (hY : ∀ i, ∀ hu : 1-p i-p i ∈ unitary (H →L[ℂ] H), ∀ ρ, Y ρ →
      Y (conjugateRep ρ (1-p i-p i) hu)) (s : Finset (Fin m)) :
    ∃ f, Blends Y f ∧ ∀ j ∈ s, ∀ a, Commute (p j) (f a) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨ρ,hρ⟩ := h₀
    exact ⟨_,.atom ρ hρ,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hc⟩ := ih
    let U := 1-p i-p i
    have hus : star U = U := by unfold U;rw [star_sub,star_sub,hp.self,star_one]
    have hui : U*U = 1 := by
      simp only [U,sub_mul,mul_sub,one_mul,mul_one,hp.square]
      abel
    have hu : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [hus,hui],by rw [hus,hui]⟩
    refine ⟨_,hf.mid (hf.reflect hu (hY i hu)),?_⟩
    intro j hj a
    apply Commute.smul_right
    rcases Finset.mem_insert.mp hj with rfl|hj
    · change p j * (f a + U * f a * star U) = (f a + U * f a * star U) * p j
      have hc' : Commute U (f a + U * f a * star U) := by
        change U * _ = _ * U
        rw [hus,mul_add,add_mul,← mul_assoc U,← mul_assoc U U,hui,one_mul,
          mul_assoc (U * f a),hui,mul_one,add_comm]
      have he := hc'.eq
      generalize f a + U * f a * star U = T at he ⊢
      simp only [U,sub_mul,mul_sub,one_mul,mul_one] at he
      have h2 : (2 : ℂ) • (p j*T - T*p j) = 0 := by
        rw [two_smul]
        calc
          _ = (T-T*p j-T*p j)-(T-p j*T-p j*T) := by abel
          _ = 0 := by rw [he,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    · have hij : i ≠ j := by rintro rfl; exact hi hj
      have hh : Commute (p i) (p j) := (hp.orth i j hij).trans (hp.orth j i hij.symm).symm
      have hU : Commute U (p j) := ((Commute.one_left _).sub_left hh).sub_left hh
      exact (hc j hj a).add_right (conjugate_commute hu hU (hc j hj a))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (τ : Rep A H)

theorem blend_limit [SeparableSpace A]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    {Y : Rep A H → Prop} (he : ∀ ρ, Y ρ → ExtendsOn B τ ρ)
    (h₀ : ∃ ρ, Y ρ) {π : Rep A H} (hπ : ExtendsOn B τ π)
    {D : ℕ → Set (H →L[ℂ] H)} (hm : Monotone D)
    {m : ℕ → ℕ} {p : ∀ n, Fin (m n) → H →L[ℂ] H} (hp : Levels D p)
    (hc : ∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a)) (hmax : Determining π D)
    (hY : ∀ n i, ∀ hu : 1-p n i-p n i ∈ unitary (H →L[ℂ] H), ∀ ρ, Y ρ →
      Y (conjugateRep ρ (1-p n i-p n i) hu)) :
    ∃ G : ℕ → A → H →L[ℂ] H, (∀ n, Blends Y (G n)) ∧
      ∀ a x y, Tendsto (fun n => ⟪x,G n a y⟫_ℂ) alongNat (𝓝 ⟪x,π a y⟫_ℂ) := by
  choose G hG hcomm using fun n => blend_partition (hp.part n) h₀ (hY n) Finset.univ
  obtain ⟨f,hf,ht⟩ := weak_limit_maps G (fun n => (hG n).properties.1)
    (fun n => (hG n).properties.2.1) (fun n => (hG n).properties.2.2)
  have hfix (b) (hb : b ∈ B) : f b = π b := by
    rw [hπ _ hb]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have he' (n) : G n b = τ b := (hG n).agree B τ he _ hb
    exact tendsto_nhds_unique (ht b x y) (by simpa only [he'] using
      (tendsto_const_nhds (x := ⟪x,τ b y⟫_ℂ) (f := alongNat)))
  have hD (k) (T) (hT : T ∈ D k) (a : A) : Commute T (f a) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← star_star T,← adj_pair,star_star]
    refine tendsto_nhds_unique (ht a (star T x) y) ((ht a x (T y)).congr' ?_)
    filter_upwards [(eventually_ge_atTop k).filter_mono
      (show alongNat ≤ atTop from Ultrafilter.of_le _)] with n hn
    have hh : Commute (G n a) T := by
      apply commute_span _ T (hp.span n (hm hn hT))
      rintro _ ⟨i,rfl⟩
      exact (hcomm n i (Finset.mem_univ i) a).symm
    rw [adj_pair,star_star,← mul_apply_eq_comp,hh.eq,mul_apply_eq_comp]
  refine ⟨G,hG,fun a x y => ?_⟩
  rw [← contract_diagonal B π hsep hm hp hc hmax f hf hfix hD a]
  exact ht a x y

end PureSW
end