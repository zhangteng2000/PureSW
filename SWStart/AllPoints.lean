import SWStart.ColumnTransfer

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem transfer_intertwiner (hs : ShiftModel τ) {z w : Xset B τ}
    (hcont : ∀ x, ContinuousAt (fun r => vectorFunctional (extRep B τ r) x) z)
    {T : H →L[ℂ] H} (hi : ∀ a, extRep B τ w a * T = T * extRep B τ z a) (x : H) :
    ContinuousAt (fun r => vectorFunctional (extRep B τ r) (T x)) w := by
  by_cases h0 : T = 0
  · rw [h0,zero_apply]
    exact (transfer_contraction B τ hs (hcont 0) (T := 0) (w := w) (by simp) (by simp))
  let c : ℂ := ‖T‖
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
  have h := transfer_contraction B τ hs (hcont (c • x)) (w := w) (T := c⁻¹ • T)
    (fun a => by rw [mul_smul_comm,smul_mul_assoc,hi])
    (by exact (norm_smul_inv_norm (𝕜 := ℂ) h0).le)
  rwa [smul_apply,map_smul,inv_smul_smul₀ hc] at h

theorem polarize_cont {X : Type*} [TopologicalSpace X] {w : X}
    (π : X → Rep A H) (u v x y : H)
    (h₁ : ContinuousAt (fun r => repCoefficient (π r) u x) w)
    (h₂ : ContinuousAt (fun r => repCoefficient (π r) v y) w)
    (h₃ : ContinuousAt (fun r => repCoefficient (π r) (u+v) (x+y)) w)
    (h₄ : ContinuousAt (fun r => repCoefficient (π r) (u+Complex.I • v) (x+Complex.I • y)) w) :
    ContinuousAt (fun r => repCoefficient (π r) u y) w := by
  have hh := continuousAt_const (y := (1/2:ℂ)) |>.smul
    (((h₃.sub h₁).sub h₂).sub ((continuousAt_const (y := Complex.I)).smul ((h₄.sub h₁).sub h₂)))
  apply hh.congr
  apply Eventually.of_forall
  intro r
  ext a : 1
  change (1/2 : ℂ) * ((⟪u+v,π r a (x+y)⟫_ℂ - ⟪u,π r a x⟫_ℂ - ⟪v,π r a y⟫_ℂ) -
    Complex.I * (⟪u+Complex.I • v,π r a (x+Complex.I • y)⟫_ℂ - ⟪u,π r a x⟫_ℂ - ⟪v,π r a y⟫_ℂ)) =
      ⟪u,π r a y⟫_ℂ
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I]
  linear_combination (1/2 * (⟪v,π r a x⟫_ℂ - ⟪u,π r a y⟫_ℂ + Complex.I * ⟪v,π r a y⟫_ℂ)) * Complex.I_sq

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def linkVectors (π ρ : Rep A H) : Set H :=
  {y | ∃ T : H →L[ℂ] H, (∀ a, ρ a*T = T*π a) ∧ ∃ x, T x = y}

theorem dense_links {π ρ : Rep A H} (hf : FactorImage ((⊤ : StarSubalgebra ℂ A).map ρ))
    (h : ¬ NoIntertwiner ρ π) : Dense (Submodule.span ℂ (linkVectors π ρ) : Set H) := by
  let X := linkVectors π ρ
  let C := (⊤ : StarSubalgebra ℂ A).map ρ
  let M := Submodule.span ℂ X
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let q := K.starProjection
  have inv (R : H →L[ℂ] H) (h : MapsTo R X X) : MapsTo R (K : Set H) K := by
    have hm : MapsTo R (M : Set H) M := by
      intro v hv
      change v ∈ Submodule.span ℂ X at hv
      induction hv using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span (h ha)
      | zero => rw [map_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
    exact hm.closure R.continuous
  have hc (R : H →L[ℂ] H) (h : MapsTo R X X) (hs : MapsTo (star R : H →L[ℂ] H) X X) :
      Commute q R := by
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (R x) = R (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv R h (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (inv (star R) hs hy)

  have hl (R : H →L[ℂ] H) (hr : R ∈ C) : MapsTo R X X := by
    obtain ⟨a,_,rfl⟩ := hr
    rintro _ ⟨T,hT,v,rfl⟩
    exact ⟨T,hT,π a v,DFunLike.congr_fun (hT a).symm v⟩
  have hr (R : H →L[ℂ] H) (h : ∀ a ∈ C, Commute R a) : MapsTo R X X := by
    rintro _ ⟨T,hT,v,rfl⟩
    refine ⟨R*T,fun a => ?_,v,rfl⟩
    have he : Commute R (ρ a) := h _ ⟨a,by trivial,rfl⟩
    rw [← mul_assoc,← he.eq,mul_assoc,hT,mul_assoc]
  have hq : DoubleCommutes C q := by
    intro R h
    apply Commute.symm
    refine hc R (hr R h) (hr (star R) ?_)
    intro a ha
    have he := congrArg star (h _ (star_mem ha)).eq
    rw [star_mul,star_mul,star_star] at he
    exact he.symm
  obtain ⟨z,hz⟩ := hf q (fun R h => hc R (hl R h) (hl _ (star_mem h))) hq

  unfold NoIntertwiner at h
  push Not at h
  obtain ⟨p,hi,hn⟩ := h
  have hqp : q*p = p := by
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact M.le_topologicalClosure (Submodule.subset_span ⟨p,fun a => (hi a).symm,x,rfl⟩)
  have hz' : z = 1 := by
    rw [hz,smul_mul_assoc,one_mul] at hqp
    exact (smul_left_injective ℂ hn) (hqp.trans (one_smul ℂ p).symm)
  rw [hz',one_smul] at hz

  intro x
  change x ∈ K
  apply Submodule.starProjection_eq_self_iff.mp
  exact DFunLike.congr_fun hz x

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem continuous_links (hs : ShiftModel τ) {z w : Xset B τ}
    (hcont : ∀ x, ContinuousAt (fun r => vectorFunctional (extRep B τ r) x) z)
    (x y : H) (hx : x ∈ linkVectors (extRep B τ z) (extRep B τ w))
    (hy : y ∈ linkVectors (extRep B τ z) (extRep B τ w)) :
    ContinuousAt (fun r => repCoefficient (extRep B τ r) x y) w := by
  obtain ⟨T,hT,u,rfl⟩ := hx
  obtain ⟨S,hS,v,rfl⟩ := hy
  have hh (R : H →L[ℂ] H) (hi : ∀ a, extRep B τ w a * R = R * extRep B τ z a) :
      ContinuousAt (fun r => repCoefficient (extRep B τ r) (R u) (R v)) w := by
    have ht := transfer_intertwiner B τ hs hcont hi
    apply polarize_cont _ (R u) (R v) (R u) (R v) (ht u) (ht v)
    · rw [← map_add]; exact ht _
    · rw [← map_smul,← map_add]; exact ht _
  apply polarize_cont _ (T u) (S u) (T v) (S v) (hh T hT) (hh S hS)
  · exact hh (T+S) (fun a => by rw [mul_add,add_mul,hT,hS])
  · exact hh (T+Complex.I • S) (fun a => by
      rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hT,hS])

theorem continuous_link_span {X : Set H} {w : Xset B τ}
    (h : ∀ x y, x ∈ X → y ∈ X → ContinuousAt (fun r => repCoefficient (extRep B τ r) x y) w)
    (x y : H) (hx : x ∈ Submodule.span ℂ X) (hy : y ∈ Submodule.span ℂ X) :
    ContinuousAt (fun r => repCoefficient (extRep B τ r) x y) w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x y hx hy
    | zero =>
      have he (r) : repCoefficient (extRep B τ r) x 0 = 0 := by
        ext a : 1
        change ⟪x,extRep B τ r a 0⟫_ℂ = 0
        rw [map_zero,inner_zero_right]
      simp_rw [he]
      exact continuousAt_const
    | add a b _ _ ha hb =>
      apply (ha.add hb).congr
      apply Eventually.of_forall
      intro r
      ext c : 1
      exact (show ⟪x,extRep B τ r c (a+b)⟫_ℂ = _ by rw [map_add,inner_add_right]; rfl).symm
    | smul c a _ ha =>
      apply ((continuousAt_const (y := c)).smul ha).congr
      apply Eventually.of_forall
      intro r
      ext b : 1
      change c * ⟪x,extRep B τ r b a⟫_ℂ = ⟪x,extRep B τ r b (c • a)⟫_ℂ
      rw [map_smul,inner_smul_right]
  | zero =>
    have he (r) : repCoefficient (extRep B τ r) 0 y = 0 := by
      ext a : 1
      exact inner_zero_left _
    simp_rw [he]
    exact continuousAt_const
  | add a b _ _ ha hb =>
    apply (ha.add hb).congr
    apply Eventually.of_forall
    intro r
    ext c : 1
    exact (inner_add_left a b (extRep B τ r c y)).symm
  | smul c a _ ha =>
    apply ((continuousAt_const (y := star c)).smul ha).congr
    apply Eventually.of_forall
    intro r
    ext b : 1
    exact (inner_smul_left a (extRep B τ r b y) c).symm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem norm_continuous_of_links (hs : ShiftModel τ) (hp : NormPoint B τ)
    (hf : AllFactors B τ) (hl : AllLinked B τ) (v : H) :
    Continuous (fun z => vectorFunctional (extRep B τ z) v) := by
  obtain ⟨z,hz⟩ := hp
  apply continuous_iff_continuousAt.mpr
  intro x
  let f (y : H) (w) := vectorFunctional (extRep B τ w) y
  have hbound (u w : H) (r) : dist (f u r) (f w r) ≤ (‖u‖ + ‖w‖) * ‖u-w‖ := by
    rw [dist_eq_norm]
    exact vector_perturbation (extRep B τ r) (NonUnitalStarAlgHom.norm_apply_le _) u w _ _
      (fun _ => rfl) (fun _ => rfl)
  have he (r) : ExtendsOn B τ (extRep B τ r) := extRep_fix B τ r
  have hd := dense_links (hf _ (he x)) (hl _ _ (he x) (he z))
  change ContinuousAt (f v) x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have h3 : 0 < ε / 3 := by linarith
  have hc : Continuous (fun w : H => (‖v‖ + ‖w‖) * ‖v-w‖) :=
    (continuous_const.add continuous_id.norm).mul (continuous_const.sub continuous_id).norm
  have hm : v ∈ {w : H | (‖v‖ + ‖w‖) * ‖v-w‖ < ε / 3} := by
    simpa using h3
  obtain ⟨w,hw,hn⟩ := mem_closure_iff.mp (hd v)
    _ (isOpen_lt hc continuous_const) hm
  have hx : ContinuousAt (f w) x :=
    continuous_link_span B τ (continuous_links B τ hs (w := x) hz) w w hn hn
  have hh : (‖v‖ + ‖w‖) * ‖v-w‖ < ε / 3 := hw
  filter_upwards [Metric.continuousAt_iff'.mp hx _ h3] with z hz
  refine lt_of_le_of_lt (dist_triangle4 (f v z) (f (w) z)
    (f (w) x) (f v x)) ?_
  rw [dist_comm (f (w) x) (f v x)]
  linarith [hbound v (w) z, hbound v (w) x]

theorem every_extension_continuous (hin : FactorInputs B τ) (v : Copies H) :
    Continuous (fun z => vectorFunctional (extRep B (copiesRep τ) z) v) := by
  obtain ⟨hB,hA,hsep,hK,⟨x,hx⟩,_,hc,_⟩ := show FactorInputs B τ from hin
  let _ : SeparableSpace (Copies H) := copies_separable
  let _ : SeparableSpace (Copies (Copies H)) := copies_separable
  have hs := forced_small B τ hin
  have hp := (small_fiber_factors B hin hs).1
  have hx' : ‖slot 0 x‖ = 1 := ((slot 0).norm_map x).trans hx
  refine norm_continuous_of_links B _ (copies_shift_model τ) hp
    (fun _ he => factor_at_norm_point B hsep (copies_factor B hc) hx' ?_ he) ?_ v
  · exact point_of_separable B _ (small_copies B τ hc hx hs)
  intro π ρ hπ hρ h
  have h₁ : ExtendsOn B (copiesRep (copiesRep τ)) (copiesRep π) :=
    fun b hb => congrArg repeatOp (hπ b hb)
  have h₂ : ExtendsOn B (copiesRep (copiesRep τ)) (copiesRep ρ) :=
    fun b hb => congrArg repeatOp (hρ b hb)
  have hx'' : ‖slot 0 (slot 0 x)‖ = 1 := ((slot 0).norm_map _).trans hx'
  exact no_disjoint_at_point B _ hsep (copies_shift_model _)
    (point_of_separable B _ (small_copies B τ hc hx hs)) hx'' h₁ h₂
    (model_shifts B _ (copies_shift_model π)).1 (model_shifts B _ (copies_shift_model ρ)).1
    (copies_disjoint h)

theorem exclude_any_family (hin : FactorInputs B τ) (π : Rep A (Copies H))
    (he : ExtendsOn B (copiesRep τ) π) {x : Copies H} (hx : ‖x‖ = 1) :
    ¬ CentralizingFamily B (copiesRep τ) π x := by
  obtain ⟨z,rfl⟩ := extRep_surjective B _ π he
  exact exclude_centralizing_family B τ hin hx (z := z)
    (every_extension_continuous B τ hin x).continuousAt

end PureSW
end