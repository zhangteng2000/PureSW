import SWStart.FibreCentre

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem bounded_transform (z : A) :
    ∃ c : A, ‖c‖ ≤ 1 ∧ ‖c * star z‖ ≤ 1 ∧ 1-c = c * star z * z ∧ ‖c*star z+c*star z‖ ≤ 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  have h : IsStrictlyPositive (1 + star z*z) :=
    IsStrictlyPositive.add_nonneg (by cfc_tac) (star_mul_self_nonneg z)
  obtain ⟨u,hu⟩ := h.isUnit
  let c := (↑u⁻¹ : A)
  have hright : (1+star z*z)*c = 1 := by rw [← hu]; exact u.mul_inv
  have hleft : c*(1+star z*z) = 1 := by rw [← hu]; exact u.inv_mul
  have hc : star c = c := by
    have he := congrArg star hright
    rw [star_mul,star_add,star_one,star_mul,star_star] at he
    calc
      star c = star c*((1+star z*z)*c) := by rw [hright,mul_one]
      _ = c := by rw [← mul_assoc,he,one_mul]
  have he : star c*c + star (z*c)*(z*c) = c := by
    calc
      _ = c*(1+star z*z)*c := by rw [hc,star_mul,hc,mul_add,mul_one,add_mul]; simp only [mul_assoc]
      _ = c := by rw [hleft,one_mul]
  have h1 := star_mul_self_nonneg c
  have h2 := star_mul_self_nonneg (z*c)
  have hc1 : ‖c‖ ≤ 1 := by
    have hle : star c*c ≤ c := (le_add_of_nonneg_right h2).trans_eq he
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h1
    rw [CStarRing.norm_star_mul_self] at hnorm
    nlinarith [norm_nonneg c]
  have hc2 : ‖z*c‖ ≤ 1 := by
    have hle : star (z*c)*(z*c) ≤ c := (le_add_of_nonneg_left h1).trans_eq he
    have hnorm := (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h2).trans hc1
    rw [CStarRing.norm_star_mul_self] at hnorm
    nlinarith [norm_nonneg (z*c)]
  refine ⟨c,hc1,?_,?_,?_⟩
  · have hh := norm_star (z*c)
    rw [star_mul,hc] at hh
    exact hh.trans_le hc2
  · rw [mul_add,mul_one,← mul_assoc] at hleft
    exact sub_eq_iff_eq_add'.mpr hleft.symm
  · let w := z*c+z*c
    have hpos := star_mul_self_nonneg (1-c-c)
    have hle : star w*w ≤ 1 := by
      have hmul : star (z*c)*(z*c) = c - c*c := by
        rw [hc] at he
        exact eq_sub_of_add_eq' he
      have he' : 1 - star w*w = star (1-c-c)*(1-c-c) := by
        simp only [w,star_add,star_sub,star_one,hc,add_mul,mul_add,hmul,sub_mul,mul_sub,mul_one,one_mul]
        abel
      exact sub_nonneg.mp (he'.symm ▸ hpos)
    have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg w)
    rw [CStarRing.norm_star_mul_self] at hh
    have hw : ‖w‖ ≤ 1 := by
      nontriviality A
      rw [norm_one] at hh
      nlinarith [norm_nonneg w]
    rw [← norm_star] at hw
    simpa only [w,star_add,star_mul,hc] using hw

theorem approach_unit (π : Rep A H) {Z : H →L[ℂ] H}
    (hz : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map π) Z)
    {x y : H} (h : Z x = y) (h' : star Z y = x) :
    ∃ b : ℕ → A, (∀ n, ‖b n‖ ≤ 1) ∧ Tendsto (fun n => π (b n) x) atTop (𝓝 y) := by
  have hb : y ∈ closure {v | ∃ b : A, ‖b‖ ≤ 1 ∧ π b x = v} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨a,_,rfl⟩,ha⟩ := mixed_approx hz y x (show 0 < ε^2/2 by positivity)
    change ‖star (π a) y - star Z y‖^2 + ‖π a x-Z x‖^2 < _ at ha
    rw [h,h'] at ha
    obtain ⟨c,hc,hc',he,hn⟩ := bounded_transform (star a)
    rw [star_star] at hc' he hn
    refine ⟨_,⟨_,hn,rfl⟩,?_⟩
    have hh : (π (c*a+c*a)) x - y = π c (π a x-y)+π (c*a) (x-star (π a) y) := by
      have h₀ : π c y+π (c*a) (star (π a) y) = y := by
        rw [← map_star,← mul_apply_eq_comp,← map_mul,← he,map_sub,map_one,
          sub_apply,one_apply_eq_self,add_sub_cancel]
      rw [map_add,add_apply,map_sub,map_sub,map_mul,mul_apply_eq_comp]
      rw [map_mul,mul_apply_eq_comp] at h₀
      nth_rw 1 [← h₀]
      abel
    have hc₀ (d : A) (hd : ‖d‖ ≤ 1) (v : H) : ‖π d v‖ ≤ ‖v‖ :=
      ((π d).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((NonUnitalStarAlgHom.norm_apply_le _ _).trans hd))
    rw [dist_comm,dist_eq_norm,hh]
    apply lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (hc₀ _ hc _) (hc₀ _ hc' _)))
    rw [norm_sub_rev x]
    nlinarith [sq_nonneg (‖star (π a) y-x‖ - ‖π a x-y‖)]
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hb
  choose b hn he using hv
  exact ⟨b,hn,by simp only [he];exact hv'⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
   (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (σ : Rep A H)
   (τ : Rep A K)

/-- On the cyclic subspace the vector defines a trace on the commutant. -/
def RightTrace (x : H) : Prop :=
  ∀ T ∈ commutantAlgebra (B.map σ),
    (∀ v, T v ∈ orbitSpace (σ.comp B.subtype) x) →
    (∀ v, star T v ∈ orbitSpace (σ.comp B.subtype) x) →
    ∀ S ∈ commutantAlgebra (B.map σ), ⟪x,T (S x)⟫_ℂ = ⟪x,S (T x)⟫_ℂ

theorem right_approach {x z : H} (h : RightTrace B σ x)
    (hz : z ∈ orbitSpace (σ.comp B.subtype) x)
    (he : vectorFunctional (σ.comp B.subtype) x = vectorFunctional (σ.comp B.subtype) z) :
    ∃ b : ℕ → B, (∀ n, ‖(b n:A)‖ ≤ 1) ∧ Tendsto (fun n => σ (b n) x) atTop (𝓝 z) := by
  let C := B.map σ
  let R := commutantAlgebra C
  let ρ := σ.comp B.subtype
  obtain ⟨v,hv,hs,hl,hr,hi⟩ := match_vector ρ ρ x z he
  have hl' : v x = z := by simpa only [map_one,one_apply_eq_self] using hl 1
  have hr' : star v z = x := by simpa only [map_one,one_apply_eq_self,← ContinuousLinearMap.star_eq_adjoint] using hr 1
  have hm : v ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact ContinuousLinearMap.ext (hi ⟨b,hb⟩)
  have hp (w) : v w ∈ orbitSpace ρ x := by
    refine orbit_ind ρ z (P := fun y => y ∈ orbitSpace ρ x)
      (Submodule.isClosed_topologicalClosure _) ?_ (hv w)
    intro a
    refine orbit_ind ρ x (P := fun y => ρ a y ∈ orbitSpace ρ x)
      ((Submodule.isClosed_topologicalClosure _).preimage (ρ a).continuous) ?_ hz
    intro b
    rw [← mul_apply_eq_comp,← map_mul]
    exact orbit_mem _ _ _
  have hR : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let γ : Rep R H := R.subtype
  have hγ : vectorFunctional γ x = vectorFunctional γ z := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪x,a.val x⟫_ℂ = ⟪z,a.val z⟫_ℂ
    have hv' : star v ∈ R := star_mem hm
    have h₁ := h v hm hp hs _ hv'
    rw [hl',hr'] at h₁
    have h₂ := h v hm hp hs _ (R.mul_mem (R.mul_mem hv' hm) hv')
    simp only [mul_apply_eq_comp,hl',hr'] at h₂
    have hvv : v (star v x) = x := by
      apply sub_eq_zero.mp
      apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
      have h₃ : ⟪v (star v x),x⟫_ℂ = ⟪x,v (star v x)⟫_ℂ := by
        rw [adj_pair v,adj_pair (star v),star_star]
      have h₄ : ⟪v (star v x),v (star v x)⟫_ℂ = ⟪x,x⟫_ℂ := by
        rw [adj_pair v,adj_pair (star v),star_star,h₂]
      rw [inner_sub_left,inner_sub_right,inner_sub_right,h₄,h₃,h₁,sub_self]
    have hh := h (star v) hv' hs (by rw [star_star]; exact hp) _ (R.mul_mem a.property hm)
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hl',← adj_pair,hl',hvv] at hh
    exact hh.symm
  obtain ⟨Z,_,_,hz₁,hz₂,hcomm⟩ := match_vector γ γ x z hγ
  have hx₁ : Z x = z := by simpa only [map_one,one_apply_eq_self] using hz₁ 1
  have hx₂ : star Z z = x := by simpa only [map_one,one_apply_eq_self,← ContinuousLinearMap.star_eq_adjoint] using hz₂ 1
  apply approach_unit ρ _ hx₁ hx₂
  intro t ht
  have hm' : t ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact ht _ ⟨(⟨b,hb⟩ : B),by trivial,rfl⟩
  exact (show Commute Z t from ContinuousLinearMap.ext (hcomm ⟨t,hm'⟩)).symm

theorem transport_approach {x : H} {y z : K} (h : RightTrace B σ x)
    (he : vectorFunctional (τ.comp B.subtype) y = vectorFunctional (σ.comp B.subtype) x)
    (hz : z ∈ orbitSpace (τ.comp B.subtype) y)
    (he' : vectorFunctional (τ.comp B.subtype) z = vectorFunctional (τ.comp B.subtype) y) :
    ∃ b : ℕ → B, (∀ n, ‖(b n:A)‖ ≤ 1) ∧ Tendsto (fun n => τ (b n) y) atTop (𝓝 z) := by
  obtain ⟨w,hw,hi,hn⟩ := match_inner B τ σ he
  have hw₁ : w z ∈ orbitSpace (σ.comp B.subtype) x := by
    apply orbit_ind (τ.comp B.subtype) y (P := fun t => w t ∈ orbitSpace (σ.comp B.subtype) x)
      ((Submodule.isClosed_topologicalClosure _).preimage w.continuous) _ hz
    intro a
    change w (τ a y) ∈ orbitSpace (σ.comp B.subtype) x
    rw [hw]
    exact orbit_mem _ _ a
  have hw₂ : vectorFunctional (σ.comp B.subtype) x = vectorFunctional (σ.comp B.subtype) (w z) := by
    rw [← he,← he']
    apply ContinuousLinearMap.ext
    intro b
    change ⟪z,τ b z⟫_ℂ = ⟪w z,σ b (w z)⟫_ℂ
    rw [← hi,hn _ hz]
  obtain ⟨b,hb,ht⟩ := right_approach B σ h hw₁ hw₂
  refine ⟨b,hb,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  change ‖σ (b n) x-w z‖ = ‖τ (b n) y-z‖
  rw [← hw,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    hn (τ (b n) y-z) ((orbitSpace _ _).sub_mem (orbit_mem _ _ (b n)) hz)]

end PureSW
end