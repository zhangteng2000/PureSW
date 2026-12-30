import SWStart.WeakBall

/-! Step 1 of Proposition 4.2. Strict bounds on the unit ball of the commutant define an open set. -/
noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H X A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] [CStarAlgebra A]

def ballOp (k : weakBall H) := (weakBall_realize k.property).choose

theorem ballOp_le (k : weakBall H) : ‖ballOp k‖ ≤ 1 :=
  (weakBall_realize k.property).choose_spec.1

theorem ballOp_inner (k : weakBall H) (x y : H) :
    ⟪ballOp k x,y⟫_ℂ = k.val (x,y) :=
  congrFun (weakBall_realize k.property).choose_spec.2 (x,y)

theorem ballOp_surj (T : H →L[ℂ] H) (ht : ‖T‖ ≤ 1) : ∃ k : weakBall H, ballOp k = T := by
  let k : weakBall H := ⟨matrixValues T,subset_closure ⟨T,by
    rwa [mem_closedBall,dist_zero_right],rfl⟩⟩
  exact ⟨k,ContinuousLinearMap.ext fun x => ext_inner_right ℂ (ballOp_inner k x)⟩

theorem ballOp_continuous (x y : H) : Continuous (fun k : weakBall H => ⟪ballOp k x,y⟫_ℂ) := by
  simp_rw [ballOp_inner]
  exact (continuous_apply _).comp continuous_subtype_val

theorem continuous_varying_left (k : X → weakBall H) (hk : Continuous k)
    (f : X → H) (hf : Continuous f) (y : H) :
    Continuous (fun z => ⟪ballOp (k z) (f z),y⟫_ℂ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc := ((ballOp_continuous (f z) y).comp hk).continuousAt (x := z)
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto z)).mul_const ‖y‖
  rw [zero_mul] at ht
  have hl : Tendsto (fun t => ⟪ballOp (k t) (f t - f z),y⟫_ℂ) (𝓝 z) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro t
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ballOp_le _))) (norm_nonneg _))
  have h := hl.add hc.tendsto
  simp only [Function.comp_apply,map_sub,inner_sub_left,sub_add_cancel,zero_add] at h
  exact h

theorem continuous_varying_right (k : X → weakBall H) (hk : Continuous k)
    (x : H) (f : X → H) (hf : Continuous f) :
    Continuous (fun z => ⟪ballOp (k z) x,f z⟫_ℂ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc := ((ballOp_continuous x (f z)).comp hk).continuousAt (x := z)
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto z)).const_mul ‖x‖
  rw [mul_zero] at ht
  have hl : Tendsto (fun t => ⟪ballOp (k t) x,f t - f z⟫_ℂ) (𝓝 z) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro t
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ballOp_le _))) (norm_nonneg _))
  have h := hl.add hc.tendsto
  simp only [Function.comp_apply,inner_sub_right,sub_add_cancel,zero_add] at h
  exact h

def commGraph (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Set (X × weakBall H) :=
  {p | ∀ a, Commute (ballOp p.2) (σ p.1 a)}

theorem commGraph_closed (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hc : ∀ a x, Continuous (fun z => σ z a x)) : IsClosed (commGraph σ) := by
  have he : commGraph σ = {p : X × weakBall H | ∀ (a : A) (x y : H),
      ⟪ballOp p.2 (σ p.1 a x),y⟫_ℂ = ⟪ballOp p.2 x,σ p.1 (star a) y⟫_ℂ} := by
    ext p
    constructor
    · intro h a x y
      have heq : ballOp p.2 (σ p.1 a x) = σ p.1 a (ballOp p.2 x) := DFunLike.congr_fun (h a).eq x
      rw [heq,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    · intro h a
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      have ht := h a x y
      rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at ht
      exact ht
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_varying_left _ continuous_snd _ ((hc a x).comp continuous_fst) y)
      (continuous_varying_right _ continuous_snd x _ ((hc (star a) y).comp continuous_fst))

def smallCommutant (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : (H →L[ℂ] H) → ℂ)
    (ε : ℝ) : Set X :=
  {x | ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ a, Commute T (σ x a)) → ‖g T‖ < ε}

/-- For a weak operator continuous test on the ball, a strict bound on every commuting contraction is open. -/
theorem smallCommutant_open (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hc : ∀ a x, Continuous (fun z => σ z a x))
    (g : (H →L[ℂ] H) → ℂ) (hg : Continuous (fun k : weakBall H => g (ballOp k)))
    (ε : ℝ) : IsOpen (smallCommutant σ g ε) := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  let bad := commGraph σ ∩ {p : X × weakBall H | ε ≤ ‖g (ballOp p.2)‖}
  have hcl : IsClosed bad :=
    (commGraph_closed σ hc).inter (isClosed_le continuous_const (hg.norm.comp continuous_snd))
  have he : smallCommutant σ g ε = (Prod.fst '' bad)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨⟨z,k⟩,⟨hz,hl⟩,rfl⟩
      exact (not_lt_of_ge hl) (hx (ballOp k) (ballOp_le k) hz)
    · intro hx T hT hcom
      obtain ⟨k,rfl⟩ := ballOp_surj T hT
      exact lt_of_not_ge fun hn => hx ⟨(x,k),⟨hcom,hn⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hcl).isOpen_compl

end PureSW
end