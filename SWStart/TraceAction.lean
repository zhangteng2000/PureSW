import SWStart.MatchVector

/-! In the cyclic representation of a B-central extension of a trace, compression commutes with the right action. -/
noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : StarSubalgebra ℂ A)
    (τ : Rep A H) {y : H}

def CentralVector (y : H) : Prop :=
  ∀ a : A, ∀ b : B, vectorFunctional τ y ((b:A)*a) = vectorFunctional τ y (a*(b:A))

theorem central_move (h : CentralVector B τ y) (a : A) (b : B) :
    ⟪τ (star (b:A)) y,τ a y⟫_ℂ = ⟪y,τ a (τ b y)⟫_ℂ := by
  have h' := h a b
  change ⟪y,τ ((b:A)*a) y⟫_ℂ = ⟪y,τ (a*(b:A)) y⟫_ℂ at h'
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp] at h'
  rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,h']

theorem central_distance (h : CentralVector B τ y) {T : H →L[ℂ] H}
    (hs : star T = T) (ht : ∀ b ∈ B, Commute T (τ b)) (b : B) :
    dist (τ (star (b:A)) y) (T y) = dist (τ b y) (T y) := by
  have hn : ‖τ (star (b:A)) y‖^2 = ‖τ b y‖^2 := by
    have hh := h (b:A) (star b)
    change vectorFunctional τ y (star (b:A)*(b:A)) =
      vectorFunctional τ y ((b:A)*star (b:A)) at hh
    change ‖cyclicMap τ y (star (b:A))‖^2 = ‖cyclicMap τ y b‖^2
    rw [cyclic_norm,cyclic_norm,star_star,hh]
  have he : ⟪τ (star (b:A)) y,T y⟫_ℂ = ⟪T y,τ b y⟫_ℂ := by
    rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ← mul_apply_eq_comp,(ht b b.property).eq.symm,mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left T,← ContinuousLinearMap.star_eq_adjoint,hs]
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ),hn,he,inner_re_symm]

theorem central_eval [IsClosed (B : Set A)] (h : CentralVector B τ y) {T : H →L[ℂ] H}
    (hs : star T = T) (ht : ∀ b ∈ B, Commute T (τ b))
    (ho : T y ∈ orbitSpace (τ.comp B.subtype) y) (a : A) :
    ⟪T y,τ a y⟫_ℂ = ⟪y,τ a (T y)⟫_ℂ := by
  obtain ⟨v,hv',hv⟩ := mem_closure_iff_seq_limit.mp
    (show T y ∈ closure (range (cyclicMap (τ.comp B.subtype) y)) from ho)
  have ho' (n : ℕ) : ∃ b : B, τ b y = v n := by
    exact (show v n ∈ range (cyclicMap (τ.comp B.subtype) y) from hv' n)
  choose b hb using ho'
  have h1 : Tendsto (fun n => τ (b n) y) atTop (𝓝 (T y)) := by simp only [hb]; exact hv
  have h2 : Tendsto (fun n => τ (star (b n : A)) y) atTop (𝓝 (T y)) := by
    rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
    simpa only [central_distance B τ h hs ht] using h1
  have h3 := h2.inner (𝕜 := ℂ) (tendsto_const_nhds (x := τ a y))
  have h4 := (tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) ((τ a).continuous.continuousAt.tendsto.comp h1)
  exact tendsto_nhds_unique (h3.congr' (Eventually.of_forall (fun n => central_move B τ h a (b n)))) h4

def CornerRange (q : H →L[ℂ] H) : Prop :=
  ∀ T : H →L[ℂ] H, (∀ b ∈ B, Commute T (τ b)) → Commute T q →
    ∀ a, Commute T (q*τ a*q)

theorem central_corner [IsClosed (B : Set A)] (h : CentralVector B τ y) {q : H →L[ℂ] H}
    (hs : star q = q)
    (hy : q y = y) (ho : ∀ v, q v ∈ orbitSpace (τ.comp B.subtype) y) :
    CornerRange B τ q := by
  let S := insert q (B.map τ : Set (H →L[ℂ] H))
  have hsS : ∀ t ∈ S, star t ∈ S := by
    rintro _ (rfl|ht)
    · exact Or.inl hs
    · exact Or.inr (star_mem (show _ ∈ B.map τ from ht))
  intro Z hZ hz a
  apply Commute.symm
  apply commute_of_projections S hsS
  swap
  · rintro _ (rfl|⟨b,hb,rfl⟩)
    · exact hz
    · exact hZ b hb
  intro T hT _ ht
  have htB (b) (hb : b ∈ B) : Commute T (τ b) := ht _ (Or.inr ⟨b,hb,rfl⟩)
  have hqt := ht _ (Or.inl rfl)
  have h1 : T y ∈ orbitSpace (τ.comp B.subtype) y := by
    have he : q (T y) = T y := by rw [← mul_apply_eq_comp,hqt.eq.symm,mul_apply_eq_comp,hy]
    have hh := ho (T y)
    rwa [he] at hh
  have ha (b c : B) :
      ⟪τ b y,τ a (T (τ c y))⟫_ℂ = ⟪τ b y,T (τ a (τ c y))⟫_ℂ := by
    have hh := central_eval B τ h hT htB h1 (star (b:A)*(a*(c:A)))
    simp only [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at hh
    rw [← mul_apply_eq_comp T (τ c),(htB c c.property).eq,mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left T,← ContinuousLinearMap.star_eq_adjoint,hT,
      ← mul_apply_eq_comp T (τ b),(htB b b.property).eq,mul_apply_eq_comp]
    exact hh.symm
  have h2 (v w : H) : ⟪q v,τ a (T (q w))⟫_ℂ = ⟪q v,T (τ a (q w))⟫_ℂ := by
    apply orbit_ind (τ.comp B.subtype) y
      (P := fun z => ⟪z,τ a (T (q w))⟫_ℂ = ⟪z,T (τ a (q w))⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      _ (ho v)
    intro b
    apply orbit_ind (τ.comp B.subtype) y
      (P := fun z => ⟪τ b y,τ a (T z)⟫_ℂ = ⟪τ b y,T (τ a z)⟫_ℂ)
      (isClosed_eq (continuous_const.inner ((τ a).continuous.comp T.continuous))
        (continuous_const.inner (T.continuous.comp (τ a).continuous))) (ha b) (ho w)
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [mul_assoc _ q T,← hqt.eq,← mul_assoc T (q*τ a) q,← mul_assoc T q,hqt.eq]
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left q,← ContinuousLinearMap.adjoint_inner_left q,
    ← ContinuousLinearMap.star_eq_adjoint,hs]
  rw [← mul_apply_eq_comp q T,← hqt.eq,mul_apply_eq_comp]
  exact h2 v w

end PureSW
end