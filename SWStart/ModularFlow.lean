import SWStart.StableCentre

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem azPhase_add (s t d : ℝ) : azPhase (s+t) d = azPhase s d * azPhase t d := by
  rw [azPhase,azPhase,azPhase,← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem AzCalculus.UF (m : AzCalculus D F) (s : ℝ) :
    m.U s * F = m.ev (modCalc_wave s) := by
  have e := m.mul_phase s azRoot (modCalc_wave s) (fun _ => rfl)
  rwa [m.root] at e

theorem AzCalculus.U_add (m : AzCalculus D F) (h : DenseRange F) (s t : ℝ) :
    m.U (s+t) = m.U s * m.U t := by
  apply modCalc_cancel h
  rw [mul_assoc,m.UF,m.UF]
  symm
  apply m.mul_phase
  intro v
  change azPhase (s+t) v.val * azRoot v = azPhase s v.val * (azPhase t v.val * azRoot v)
  rw [azPhase_add,mul_assoc]

theorem AzCalculus.comm (m : AzCalculus D F) (h : DenseRange F) (s : ℝ)
    (f : C(AzInterval,ℂ)) : Commute (m.U s) (m.ev f) := by
  have he (g : C(AzInterval,ℂ)) : m.ev f * m.ev g = m.ev g * m.ev f := by
    rw [← map_mul,mul_comm,map_mul]
  apply modCalc_cancel h
  have hf : m.ev f * F = F * m.ev f := by
    have hh := he azRoot
    rwa [m.root] at hh
  rw [mul_assoc,mul_assoc,hf,← mul_assoc,m.UF,he]

theorem StandardModular.dense_F (d : StandardModular R x) : DenseRange d.F :=
  plane_dense_F d.dense d.codense d.pair.defect

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem modCalc_wave_joint :
    Continuous (fun p : ℝ × AzInterval => azPhase p.1 p.2.val * azRoot p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,t⟩
  by_cases h : azRoot t = 0
  · rw [ContinuousAt, h,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul,modCalc_phase_norm,one_mul]
    have hr := ((azRoot.continuous.comp
      (continuous_snd : Continuous (Prod.snd : ℝ × AzInterval → AzInterval))).continuousAt
        (x := (s,t))).norm
    simpa only [Function.comp_apply,ContinuousAt,h,norm_zero] using hr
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
  apply ContinuousAt.mul _ (azRoot.continuous.comp continuous_snd).continuousAt
  unfold azPhase
  fun_prop (disch := assumption)

theorem modCalc_wave_continuous : Continuous modCalc_wave :=
  (ContinuousMap.curry (⟨_,modCalc_wave_joint⟩ : C(ℝ × AzInterval,ℂ))).continuous

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem azFunction_induction (p : C(AzInterval,ℂ) → Prop)
    (hc : ∀ z, p (ContinuousMap.const _ z)) (hd : p azCoord)
    (ha : ∀ f g, p f → p g → p (f+g))
    (hm : ∀ f g, p f → p g → p (f*g))
    (h : IsClosed {f | p f}) (f : C(AzInterval,ℂ)) : p f := by
  let W := Set.range azCoord
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_range azCoord.continuous)
  let a : C(AzInterval,W) :=
    ⟨fun t => ⟨azCoord t,⟨t,rfl⟩⟩,azCoord.continuous.subtype_mk _⟩
  have hr (z : W) : z.val.re ∈ AzInterval := by
    obtain ⟨z,t,rfl⟩ := z
    exact t.property
  let b : C(W,AzInterval) := ⟨fun z => ⟨z.val.re,hr z⟩,by fun_prop⟩
  have claim (g : C(W,ℂ)) : p (g.comp a) := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r => exact hc r
    | id => exact hd
    | star_id =>
      have hs : star azCoord = azCoord := by
        ext t
        exact Complex.conj_ofReal _
      exact (show p (star azCoord) by rwa [hs])
    | add f g hf hg => exact ha _ _ hf hg
    | mul f g hf hg => exact hm _ _ hf hg
    | frequently g hg =>
      change g.comp a ∈ {f | p f}
      rw [← h.closure_eq]
      apply mem_closure_of_frequently_of_tendsto hg
      exact (show Continuous (fun v : C(W,ℂ) => v.comp a) by fun_prop).tendsto g
  exact claim (f.comp b)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem AzCalculus.ev_cont (m : AzCalculus D F) : Continuous m.ev := by
  have h : Continuous m.ev.toAlgHom.toLinearMap :=
    (m.ev.toAlgHom.toLinearMap.mkContinuous 1 (by
      intro y
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le m.ev y)).continuous
  exact h

theorem AzCalculus.U_cont (m : AzCalculus D F) (hf : DenseRange F) (v : H) :
    Continuous (fun s => m.U s v) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h : ∀ᶠ s in 𝓝 t, ∀ y, ‖(m.U s - m.U t) y‖ ≤ 2 * ‖y‖ := by
    apply Eventually.of_forall
    intro s y
    rw [sub_apply,two_mul]
    exact (norm_sub_le _ _).trans_eq (by
      rw [unitary_preserves_norm (m.unitary s),unitary_preserves_norm (m.unitary t)])
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply hf.induction_on (p := fun y => Tendsto (fun s => (m.U s - m.U t) y)
    (𝓝 t) (𝓝 0)) v (strong_zero_closed (by norm_num) h)
  intro y
  have hh : Continuous (fun s => m.ev (modCalc_wave s) y) :=
    (m.ev_cont.comp modCalc_wave_continuous).clm_apply continuous_const
  have ht := (hh.tendsto t).sub_const (m.ev (modCalc_wave t) y)
  rw [sub_self] at ht
  simp only [← mul_apply_eq_comp,sub_mul,m.UF,sub_apply]
  exact ht

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem AzCalculus.eigen (m : AzCalculus D F) {v : H} {t : AzInterval}
    (hv : D v = azCoord t • v) (f : C(AzInterval,ℂ)) : m.ev f v = f t • v := by
  apply azFunction_induction (fun g => m.ev g v = g t • v) _ _ _ _ _ f
  · intro c
    change m.ev (algebraMap ℂ _ c) v = c • v
    rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]
  · rwa [m.coord]
  · intro g h hg hh
    rw [map_add,add_apply,hg,hh,ContinuousMap.add_apply,add_smul]
  · intro g h hg hh
    rw [map_mul,mul_apply_eq_comp,hh,map_smul,hg,ContinuousMap.mul_apply,
      smul_comm,mul_smul]
  · exact isClosed_eq (m.ev_cont.clm_apply continuous_const)
      ((continuous_eval_const t : Continuous (fun g : C(AzInterval,ℂ) => g t)).smul continuous_const)

def azOrigin : AzInterval := ⟨0,by norm_num⟩

theorem AzCalculus.U_fixed (m : AzCalculus D F) {v : H} (hy : D v = 0) (s : ℝ) :
    m.U s v = v := by
  have he : D v = azCoord azOrigin • v := by
    change D v = ((0:ℝ):ℂ) • v
    rw [hy,Complex.ofReal_zero,zero_smul]
  have hF := m.eigen he azRoot
  rw [m.root,show azRoot azOrigin = 1 by simp [azRoot,azOrigin],one_smul] at hF
  have h := m.eigen he (modCalc_wave s)
  rw [← m.UF,mul_apply_eq_comp,hF,show modCalc_wave s azOrigin = 1 by
    simp [modCalc_wave,azPhase,azRoot,azOrigin],one_smul] at h
  exact h

theorem StandardModular.U_fixed (d : StandardModular R x) (s : ℝ) :
    d.m.U s x = x := d.m.U_fixed (plane_unit R x).1 s

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

def azReflect : C(AzInterval,AzInterval) :=
  ⟨fun t => ⟨-t.val,by
    obtain ⟨h,k⟩ := t.property
    constructor <;> linarith⟩,by fun_prop⟩

def azDual (f : C(AzInterval,ℂ)) := star (f.comp azReflect)

theorem azDual_apply (f : C(AzInterval,ℂ)) (t : AzInterval) :
    azDual f t = star (f (azReflect t)) := rfl

theorem azDual_continuous : Continuous azDual := by
  unfold azDual
  fun_prop

theorem azDual_coord : azDual azCoord = -azCoord := by
  ext t
  change star ((-t.val : ℝ):ℂ) = -(t.val:ℂ)
  simp [Complex.star_def]

theorem azDual_wave (s : ℝ) : azDual (modCalc_wave s) = modCalc_wave s := by
  ext t
  change star (azPhase s (-t.val) * (Real.sqrt (1-(-t.val)^2):ℂ)) =
    azPhase s t.val * (Real.sqrt (1-t.val^2):ℂ)
  rw [Complex.star_def,map_mul,Complex.conj_ofReal,neg_sq,← Complex.star_def,modCalc_phase_adj]
  have he : azPhase (-s) (-t.val) = azPhase s t.val := by
    rw [azPhase,azPhase,sub_neg_eq_add,← sub_eq_add_neg]
    push_cast
    congr 1
    ring
  rw [he]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

theorem StandardModular.J_ev (d : StandardModular R x) (f : C(AzInterval,ℂ)) (v : H) :
    d.j.J (d.m.ev f v) = d.m.ev (azDual f) (d.j.J v) := by
  have h (g : C(AzInterval,ℂ)) :
      ∀ y : H, d.j.J (d.m.ev g y) = d.m.ev (azDual g) (d.j.J y) := by
    apply azFunction_induction (fun g => ∀ y, d.j.J (d.m.ev g y) =
      d.m.ev (azDual g) (d.j.J y)) _ _ _ _ _ g
    · intro c y
      change d.j.J (d.m.ev (algebraMap ℂ _ c) y) =
        d.m.ev (algebraMap ℂ _ (star c)) (d.j.J y)
      rw [AlgHomClass.commutes,AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one,smul_apply,smul_apply,one_apply_eq_self,
        one_apply_eq_self,d.j.conj]
    · intro y
      rw [d.m.coord,d.jd,azDual_coord,map_neg,d.m.coord,neg_apply]
    · intro g h hg hh y
      have he : azDual (g+h) = azDual g + azDual h := by
        ext t
        simp only [azDual_apply,ContinuousMap.add_apply,star_add]
      rw [he,map_add,map_add,add_apply,add_apply,map_add,hg,hh]
    · intro g h hg hh y
      have he : azDual (g*h) = azDual g * azDual h := by
        ext t
        simp only [azDual_apply,ContinuousMap.mul_apply,star_mul]
        rw [mul_comm]
      rw [he,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hg,hh]
    · rw [Set.setOf_forall]
      apply isClosed_iInter
      intro y
      exact isClosed_eq (d.j.J.continuous.comp (d.m.ev_cont.clm_apply continuous_const))
        ((d.m.ev_cont.comp azDual_continuous).clm_apply continuous_const)
  exact h f v

theorem StandardModular.J_U (d : StandardModular R x) (s : ℝ) (v : H) :
    d.j.J (d.m.U s v) = d.m.U s (d.j.J v) := by
  apply d.dense_F.induction_on
    (p := fun y => d.j.J (d.m.U s y) = d.m.U s (d.j.J y)) v
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro y
  rw [← mul_apply_eq_comp,d.m.UF,d.J_ev,azDual_wave,d.jf,← d.fj,← mul_apply_eq_comp,d.m.UF]

end PureSW
end
