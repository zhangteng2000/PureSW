import SWStart.ModInterval

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem modCalc_sq (t : AzInterval) : 0 ≤ 1 - t.val^2 :=
  sub_nonneg.mpr (by nlinarith [t.property.1,t.property.2])

theorem modCalc_root_mul :
    azRoot * azRoot = 1 - azCoord * azCoord := by
  ext t : 1
  change (Real.sqrt (1-t.val^2):ℂ) * (Real.sqrt (1-t.val^2):ℂ) =
    1 - (t.val:ℂ) * (t.val:ℂ)
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (modCalc_sq t)]
  push_cast
  ring

theorem modCalc_root_star : star azRoot = azRoot := by
  ext t : 1
  change star (Real.sqrt (1-t.val^2):ℂ) = (Real.sqrt (1-t.val^2):ℂ)
  exact Complex.conj_ofReal _

theorem modCalc_root_pos : ∃ p : C(AzInterval,ℂ), star p * p = azRoot := by
  let p : C(AzInterval,ℂ) := ⟨fun t =>
    (Real.sqrt (Real.sqrt (1-t.val^2)):ℂ), by fun_prop⟩
  refine ⟨p,?_⟩
  ext t : 1
  change star (Real.sqrt (Real.sqrt (1-t.val^2)):ℂ) *
    (Real.sqrt (Real.sqrt (1-t.val^2)):ℂ) = (Real.sqrt (1-t.val^2):ℂ)
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Real.sqrt_nonneg _)]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {D F : H →L[ℂ] H}

theorem modCalc_spectrum (hd : ‖D‖ ≤ 1) (z : spectrum ℂ D) : z.val.re ∈ AzInterval := by
  rcases subsingleton_or_nontrivial H with h | h
  · rcases z with ⟨z,hz⟩
    rw [spectrum.of_subsingleton] at hz
    exact (Set.notMem_empty _ hz).elim
  · exact abs_le.mp ((Complex.abs_re_le_norm z.val).trans
      ((spectrum.norm_le_norm_of_mem z.property).trans hd))

set_option maxHeartbeats 450000 in
theorem modCalc_ev (hD : star D = D) (hd : ‖D‖ ≤ 1) :
    ∃ ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H), ev azCoord = D ∧ Continuous ev := by
  have hs : IsSelfAdjoint D := hD
  have hn := hs.isStarNormal
  let f : C(spectrum ℂ D, AzInterval) :=
    ⟨fun z => ⟨z.val.re,modCalc_spectrum hd z⟩, by fun_prop⟩
  let e := ContinuousMap.compStarAlgHom' ℂ ℂ f
  let g := cfcHom (R := ℂ) hn
  have hc : e azCoord = (ContinuousMap.id ℂ).restrict (spectrum ℂ D) := by
    ext z : 1
    exact hs.spectrumRestricts.rightInvOn z.property
  refine ⟨g.comp e,by rw [StarAlgHom.comp_apply,hc]; exact cfcHom_id hn,?_⟩
  change Continuous (fun t => g (e t))
  apply (cfcHom_continuous (R := ℂ) hn).comp
  change Continuous (fun t : C(AzInterval,ℂ) => t.comp f)
  fun_prop
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

variable {D F : H →L[ℂ] H}

theorem modCalc_eval_sq (h : ev azCoord = D) :
    ev azRoot * ev azRoot = 1 - D * D := by
  rw [← map_mul,modCalc_root_mul,map_sub,map_one,map_mul,h]

theorem modCalc_root (h : ev azCoord = D) :
    let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
    F = CFC.sqrt (1-D*D) → ev azRoot = F := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  intro _ _ hF
  rw [hF]
  symm
  refine CFC.sqrt_unique (modCalc_eval_sq h) ?_
  obtain ⟨p,hp⟩ := modCalc_root_pos
  rw [← hp,map_mul,map_star]
  exact star_mul_self_nonneg _

theorem modCalc_dense_root (h : ev azCoord = D)
    (hi : Function.Injective (1-D*D : H →L[ℂ] H)) : DenseRange (ev azRoot) := by
  let A := ev azRoot
  let M := (LinearMap.range A.toLinearMap).topologicalClosure
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have ha : star A = A := by unfold A; rw [← map_star,modCalc_root_star]
  intro v
  have hs : v - M.starProjection v = 0 := by
    apply hi
    rw [← modCalc_eval_sq h,mul_apply_eq_comp,map_zero]
    suffices he : A (v - M.starProjection v) = 0 by rw [he,map_zero]
    apply ext_inner_left ℂ
    intro y
    have hm : A y ∈ M :=
      (LinearMap.range A.toLinearMap).le_topologicalClosure ⟨y,rfl⟩
    rw [inner_zero_right,← ha,← adj_pair]
    exact (Submodule.mem_orthogonal M _).mp
      (Submodule.sub_starProjection_mem_orthogonal v) _ hm
  change v ∈ M
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hs).symm
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem modCalc_phase_zero (t : ℝ) : azPhase 0 t = 1 := by simp [azPhase]

theorem modCalc_phase_adj (s t : ℝ) : star (azPhase s t) = azPhase (-s) t := by
  unfold azPhase
  rw [Complex.star_def,← Complex.exp_conj,map_mul,map_div₀,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,map_ofNat,Complex.ofReal_neg]
  ring_nf

theorem modCalc_phase_inverse (s t : ℝ) : azPhase (-s) t * azPhase s t = 1 := by
  unfold azPhase
  rw [← Complex.exp_add,Complex.ofReal_neg]
  convert Complex.exp_zero using 2
  ring

theorem modCalc_phase_norm (s t : ℝ) : ‖azPhase s t‖ = 1 := by
  unfold azPhase
  rw [Complex.norm_exp]
  simp

theorem modCalc_phase_cont (s : ℝ) :
    Continuous (fun t : AzInterval => azPhase s t.val * azRoot t) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : azRoot t = 0
  · rw [ContinuousAt, h,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul,modCalc_phase_norm,one_mul]
    have hr := (azRoot.continuous.continuousAt (x := t)).norm
    simpa only [ContinuousAt,h,norm_zero] using hr
  have ha : 1+t.val ≠ 0 := by
    intro he
    apply h
    change (Real.sqrt (1-t.val^2):ℂ) = 0
    rw [show t.val = -1 by linarith]
    norm_num
  have hb : 1-t.val ≠ 0 := by
    intro he
    apply h
    change (Real.sqrt (1-t.val^2):ℂ) = 0
    rw [show t.val = 1 by linarith]
    norm_num
  apply ContinuousAt.mul _ azRoot.continuous.continuousAt
  unfold azPhase
  fun_prop (disch := assumption)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modCalc_cut (δ : ℝ) : C(AzInterval,ℂ) :=
  ⟨fun t => ((max (Real.sqrt (1-t.val^2)-δ) 0 : ℝ) : ℂ), by fun_prop⟩

theorem modCalc_cut_support {δ : ℝ} (hd : 0 < δ) (he : δ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ t : AzInterval, ρ < |t.val| → modCalc_cut δ t = 0 := by
  refine ⟨1-δ^2/2, by nlinarith, by nlinarith, ?_⟩
  intro t ht
  have hl : 1-t.val^2 ≤ δ^2 := by
    nlinarith [sq_nonneg (1-|t.val|),sq_abs t.val]
  have hs : Real.sqrt (1-t.val^2) ≤ δ :=
    (Real.sqrt_le_iff).mpr ⟨hd.le,hl⟩
  change ((max (Real.sqrt (1-t.val^2)-δ) 0 : ℝ) : ℂ) = 0
  rw [max_eq_right (sub_nonpos.mpr hs),Complex.ofReal_zero]

theorem modCalc_cut_bound {δ : ℝ} (hd : 0 < δ) : ‖azRoot - modCalc_cut δ‖ ≤ δ := by
  apply (ContinuousMap.norm_le _ hd.le).mpr
  intro t
  change ‖(Real.sqrt (1-t.val^2):ℂ) - ((max (Real.sqrt (1-t.val^2)-δ) 0 : ℝ) : ℂ)‖ ≤ δ
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h := Real.sqrt_nonneg (1-t.val^2)
  rcases le_total (Real.sqrt (1-t.val^2)-δ) 0 with h₁ | h₁
  · rw [max_eq_right h₁]
    constructor <;> linarith
  · rw [max_eq_left h₁]
    constructor <;> linarith
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modCalc_wave (s : ℝ) : C(AzInterval,ℂ) :=
  ⟨_,modCalc_phase_cont s⟩

theorem modCalc_wave_star (s : ℝ) : star (modCalc_wave s) = modCalc_wave (-s) := by
  ext t : 1
  have h : star (azRoot t) = azRoot t := DFunLike.congr_fun modCalc_root_star t
  change star (azPhase s t.val * azRoot t) = azPhase (-s) t.val * azRoot t
  rw [star_mul,modCalc_phase_adj,h,mul_comm]

theorem modCalc_wave_mul (s : ℝ) :
    star (modCalc_wave s) * modCalc_wave s = star azRoot * azRoot := by
  rw [modCalc_wave_star,modCalc_root_star]
  ext t : 1
  change azPhase (-s) t.val * azRoot t * (azPhase s t.val * azRoot t) = azRoot t * azRoot t
  rw [mul_mul_mul_comm,modCalc_phase_inverse,one_mul]

theorem modCalc_wave_zero : modCalc_wave 0 = azRoot := by
  ext t : 1
  change azPhase 0 t.val * azRoot t = azRoot t
  rw [modCalc_phase_zero,one_mul]

theorem modCalc_wave_phase (s : ℝ) (f g : C(AzInterval,ℂ))
    (h : ∀ t : AzInterval, g t = azPhase s t.val * f t) :
    modCalc_wave s * f = g * azRoot := by
  ext t : 1
  change azPhase s t.val * azRoot t * f t = g t * azRoot t
  rw [h,mul_right_comm]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

theorem modCalc_cut_approx :
    azRoot ∈ closure {f : C(AzInterval,ℂ) | ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ t : AzInterval, ρ < |t.val| → f t = 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have he : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨modCalc_cut δ,modCalc_cut_support hd he,
    by rw [dist_eq_norm]; exact (modCalc_cut_bound hd).trans_lt hs⟩

theorem modCalc_cut_dense (hc : Continuous ev) (hd : DenseRange (ev azRoot)) :
    Dense {x : H | ∃ (ρ : ℝ) (f : C(AzInterval,ℂ)) (y : H), 0 < ρ ∧ ρ < 1 ∧
      (∀ t : AzInterval, ρ < |t.val| → f t = 0) ∧ x = ev f y} := by
  intro v
  apply closure_minimal _ isClosed_closure (hd v)
  rintro _ ⟨y,rfl⟩
  have h : Continuous (fun f : C(AzInterval,ℂ) => ev f y) := hc.clm_apply continuous_const
  apply map_mem_closure h modCalc_cut_approx
  rintro f ⟨ρ,hρ,hρ',hf⟩
  exact ⟨ρ,f,y,hρ,hρ',hf,rfl⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

theorem modCalc_cancel {F A B : H →L[ℂ] H} (hd : DenseRange F) (h : A*F = B*F) : A = B :=
  ContinuousLinearMap.ext (fun v => congrFun
    (hd.equalizer A.continuous B.continuous (funext fun y => DFunLike.congr_fun h y)) v)

theorem modCalc_isometric {F G : H →L[ℂ] H} (he : star G * G = star F * F)
    (v : H) : ‖G v‖ = ‖F v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    adj_pair,adj_pair,← mul_apply_eq_comp,he,mul_apply_eq_comp]

theorem modCalc_extend (hd : DenseRange (ev azRoot)) (s : ℝ) :
    ∃ U : H →L[ℂ] H, U * ev azRoot = ev (modCalc_wave s) := by
  let F := ev azRoot
  let G := ev (modCalc_wave s)
  have he : star G * G = star F * F := by
    unfold G F
    rw [← map_star,← map_star,← map_mul,← map_mul,modCalc_wave_mul]
  have hb : ∃ c : ℝ, ∀ v, ‖G.toLinearMap v‖ ≤ c * ‖F.toLinearMap v‖ :=
    ⟨1,fun v => by rw [one_mul]; exact (modCalc_isometric he v).le⟩
  refine ⟨G.toLinearMap.extendOfNorm F.toLinearMap,?_⟩
  exact ContinuousLinearMap.ext (fun v =>
    LinearMap.extendOfNorm_eq (show DenseRange F.toLinearMap from hd) hb v)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

variable {U : ℝ → H →L[ℂ] H}
variable (hd : DenseRange (ev azRoot))
    (hu : ∀ s, U s * ev azRoot = ev (modCalc_wave s))
include hd hu

theorem modCalc_action (s : ℝ) (f g : C(AzInterval,ℂ))
    (h : ∀ t : AzInterval, g t = azPhase s t.val * f t) : U s * ev f = ev g := by
  apply modCalc_cancel hd
  rw [mul_assoc,← map_mul,mul_comm f,map_mul,← mul_assoc,hu,
    ← map_mul,modCalc_wave_phase s f g h,map_mul]

theorem modCalc_adjoint (s : ℝ) : star (U s) = U (-s) := by
  have hl : ev azRoot * U s = ev (modCalc_wave s) := by
    apply modCalc_cancel hd
    rw [mul_assoc,hu,← map_mul,mul_comm azRoot,map_mul]
  apply modCalc_cancel hd
  have h := congrArg star hl
  rw [star_mul,← map_star,modCalc_root_star,← map_star,modCalc_wave_star] at h
  rw [h,hu]

theorem modCalc_unitary (s : ℝ) : U s ∈ unitary (H →L[ℂ] H) := by
  have h (t : ℝ) : U (-t) * U t = 1 := by
    apply modCalc_cancel hd
    rw [one_mul,mul_assoc,hu]
    apply modCalc_action hd hu
    intro v
    change azRoot v = azPhase (-t) v.val * (azPhase t v.val * azRoot v)
    rw [← mul_assoc,modCalc_phase_inverse,one_mul]
  have h' := h (-s)
  rw [neg_neg] at h'
  exact ⟨by rw [modCalc_adjoint hd hu,h],by rw [modCalc_adjoint hd hu,h']⟩

theorem modCalc_zero : U 0 = 1 := by
  apply modCalc_cancel hd
  rw [one_mul,hu,modCalc_wave_zero]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous functional calculus for the modular coordinate, together with
the phase operators obtained by extension from the dense range of the root. -/
theorem azCalculus_exists {D F : H →L[ℂ] H} (hD : star D = D) (hd : ‖D‖ ≤ 1)
    (hi : Function.Injective (1-D*D : H →L[ℂ] H)) :
    let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
    F = CFC.sqrt (1-D*D) → Nonempty (AzCalculus D F) := by
  intro _ _ hF
  obtain ⟨ev,he,hc⟩ := modCalc_ev hD hd
  have hs := modCalc_dense_root he hi
  choose U hu using modCalc_extend hs
  exact ⟨⟨ev,he,modCalc_root he hF,U,modCalc_action hs hu,modCalc_unitary hs hu,
    modCalc_adjoint hs hu,modCalc_zero hs hu,modCalc_cut_dense hc hs⟩⟩
end PureSW
end
