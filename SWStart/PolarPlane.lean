import SWStart.PlaneExchange
import SWStart.ModInterval

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

omit [CompleteSpace H] in
def flipPlane (P : H →L[ℝ] H) : H →L[ℝ] H where
  toFun z := -(Complex.I • P (Complex.I • z))
  map_add' := by intros; simp only [smul_add,map_add,neg_add]
  map_smul' c v := by
    rw [RingHom.id_apply,smul_comm Complex.I c,map_smul,smul_comm Complex.I c,smul_neg]
  cont := by fun_prop

omit [CompleteSpace H] in
theorem flipPlane_idem (he : ∀ v, P (P v) = P v) (v : H) :
    flipPlane P (flipPlane P v) = flipPlane P v := by
  change - (Complex.I • P (Complex.I • -(Complex.I • P (Complex.I • v)))) =
    -(Complex.I • P (Complex.I • v))
  rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,he]

theorem saProject_idem (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x v : H) :
    saProject R x (saProject R x v) = saProject R x v :=
  Submodule.starProjection_eq_self_iff.mpr ((saPlane R x).starProjection_apply_mem _)

theorem saDefect_eq (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x v : H) :
    saDefect R x v = saProject R x v + flipPlane (saProject R x) v - v := by
  rw [saDefect,sub_apply,one_apply_eq_self]
  change saProject R x v - Complex.I • saProject R x (Complex.I • v) - v = _
  rw [sub_eq_add_neg (saProject R x v)]
  rfl

omit [CompleteSpace H] in
theorem planeDiff_eq (P : H →L[ℝ] H) (v : H) :
    planeDiff P v = P v - flipPlane P v := by
  change P v + Complex.I • P (Complex.I • v) = P v - -(Complex.I • P (Complex.I • v))
  rw [sub_neg_eq_add]

theorem plane_energy (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x v : H) :
    let D := saDefect R x
    let L := planeDiff (saProject R x)
    D (D v) + L (L v) = v ∧ D (L v) + L (D v) = 0 := by
  dsimp only
  simp only [saDefect_eq,planeDiff_eq,map_sub,map_add,saProject_idem,
    flipPlane_idem (saProject_idem R x)]
  constructor <;> abel

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

theorem plane_norm_sq (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x v : H) :
    ‖saDefect R x v‖^2 + ‖planeDiff (saProject R x) v‖^2 = ‖v‖^2 := by
  let D := saDefect R x
  let L := planeDiff (saProject R x)
  have h := congrArg (fun z => ⟪v,z⟫_ℝ) (plane_energy R x v).1
  change ⟪v,D (D v)+L (L v)⟫_ℝ = ⟪v,v⟫_ℝ at h
  have e : ⟪v,D (D v)⟫_ℝ = ⟪D v,D v⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,adj_pair D v,
      show star D = D from saDefect_star _ _]
  unfold L at h
  rw [inner_add_right,e,planeDiff_real_symm,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact h

theorem saDefect_bound (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    ‖saDefect R x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  nlinarith [plane_norm_sq R x v,norm_nonneg v,sq_nonneg ‖planeDiff (saProject R x) v‖]

theorem planeDiff_bound (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    ‖planeDiff (saProject R x)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  nlinarith [plane_norm_sq R x v,norm_nonneg v,sq_nonneg ‖saDefect R x v‖]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

theorem planeDiff_kernel
    (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x)
    (hz : planeDiff (saProject R x) y = 0) : y = 0 := by
  let D := saDefect R x
  have h₁ : (1-D) y = 0 := by
    apply hd.ext
    intro a ha
    have h := planeDiff_symm R x (star a x) y
    rw [hz,inner_zero_left,saDefect_left x (show star a ∈ R from star_mem ha),
      star_star,adj_pair (1-saDefect R x),star_sub,star_one,saDefect_star] at h
    rw [inner_zero_right]
    exact h
  have h₂ : (1+D) y = 0 := by
    apply hc.ext
    intro b hb
    have h := planeDiff_symm R x (star b x) y
    rw [hz,inner_zero_left,saDefect_right x (show star b ∈ commutantAlgebra R from star_mem hb),
      star_star,adj_pair (1+saDefect R x),star_add,star_one,saDefect_star] at h
    rw [inner_zero_right]
    exact h
  have h : (2:ℂ) • y = 0 := by
    rw [two_smul]
    rw [sub_apply,one_apply_eq_self] at h₁
    rw [add_apply,one_apply_eq_self] at h₂
    calc
      _ = y - D y + (y + D y) := by abel
      _ = 0 := by rw [h₁,h₂,add_zero]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem planeDiff_dense
    (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x) :
    DenseRange (planeDiff (saProject R x)) := by
  let L := planeDiff (saProject R x)
  let W := L.range.topologicalClosure
  let _ : CompleteSpace W := L.range.isClosed_topologicalClosure.completeSpace_coe
  intro v
  have h : L (v - W.starProjection v) = 0 := by
    apply ext_inner_left ℝ
    intro u
    rw [planeDiff_real_symm,inner_zero_right]
    exact (Submodule.mem_orthogonal _ _).mp (W.sub_starProjection_mem_orthogonal v)
      _ (L.range.le_topologicalClosure (show L u ∈ L.range from ⟨u,rfl⟩))
  have e := sub_eq_zero.mp (planeDiff_kernel hd hc h)
  have hm : v ∈ W := e.symm ▸ W.starProjection_apply_mem v
  unfold W at hm
  change v ∈ (L.range.topologicalClosure : Set H) at hm
  rw [Submodule.topologicalClosure_coe] at hm
  exact hm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

def RealComm (P : H →L[ℝ] H) (T : H →L[ℂ] H) : Prop := ∀ v, P (T v) = T (P v)

theorem realComm_cfcHom {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h : RealComm P T)
    (f : C(spectrum ℝ T, ℝ)) : RealComm P (cfcHom hT f) := by
  open scoped ContinuousFunctionalCalculus in
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change RealComm P (cfcHom hT (algebraMap ℝ _ r))
    rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one]
    intro v
    change P (r • v) = r • P v
    exact map_smul P r v
  | id => rwa [cfcHom_id hT]
  | star_id => rwa [map_star,cfcHom_id,hT.star_eq]
  | add f g hf hg =>
    rw [map_add]
    intro v
    rw [add_apply,add_apply,map_add,hf v,hg v]
  | mul f g hf hg =>
    rw [map_mul]
    intro v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hf,hg]
  | frequently f hf =>
    intro v
    apply (isClosed_eq (f := fun U : H →L[ℂ] H => P (U v))
      (g := fun U => U (P v)) (by fun_prop) (by fun_prop)).closure_subset
    apply mem_closure_of_frequently_of_tendsto _ ((cfcHom_continuous hT).tendsto _)
    exact hf.mono (fun _ hu => hu v)

theorem realComm_cfc {T : H →L[ℂ] H} (h : RealComm P T) (f : ℝ → ℝ) :
    RealComm P (cfc f T) := by
  exact cfc_cases (RealComm P) T f
    (fun v => by simp) (fun hf hT => realComm_cfcHom hT h ⟨_,hf.domRestrict⟩)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

theorem plane_root (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    let D := saDefect R x
    let L := planeDiff (saProject R x)
    let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
    ∃ F : H →L[ℂ] H, star F = F ∧ F*F = 1-D*D ∧ Commute F D ∧ RealComm L F ∧
      F = CFC.sqrt (1-D*D) ∧ 0 ≤ 1-D*D := by
  intro D L
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have hs : star D = D := saDefect_star _ _
  have hd : D*D ≤ 1 := by
    suffices h : star D*D ≤ 1 by rwa [hs] at h
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg D)).mp
    rw [CStarRing.norm_star_mul_self]
    have h : ‖D‖ ≤ 1 := saDefect_bound R x
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h
  have hp := sub_nonneg.mpr hd
  let F := CFC.sqrt (1-D*D)
  have hh : Commute (1-D*D) D :=
    (Commute.one_left _).sub_left ((Commute.refl D).mul_left (Commute.refl D))
  refine ⟨F,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp,
    hh.cfcₙ_nnreal NNReal.sqrt,?_,rfl,hp⟩
  have hl (v : H) : (1-D*D) v = L (L v) := by
    rw [sub_apply,one_apply_eq_self,mul_apply_eq_comp,sub_eq_iff_eq_add,add_comm]
    exact (plane_energy R x v).1.symm
  have hc : RealComm L (1-D*D) := by
    intro v
    rw [hl,hl]
  unfold F
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ _ hp]
  exact realComm_cfc hc _

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

theorem plane_square (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x v : H) :
    (1-saDefect R x * saDefect R x) v =
    planeDiff (saProject R x) (planeDiff (saProject R x) v) := by
  rw [sub_apply,one_apply_eq_self,mul_apply_eq_comp,sub_eq_iff_eq_add,add_comm]
  exact (plane_energy R x v).1.symm

theorem plane_square_injective (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x) :
    Function.Injective (1 - saDefect R x * saDefect R x : H →L[ℂ] H) := by
  intro v w h
  apply sub_eq_zero.mp
  apply planeDiff_kernel hd hc
  apply planeDiff_kernel hd hc
  rw [← plane_square,map_sub,h,sub_self]

theorem plane_square_dense (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x) :
    DenseRange (1 - saDefect R x * saDefect R x : H →L[ℂ] H) := by
  let L := planeDiff (saProject R x)
  have h : DenseRange L := planeDiff_dense hd hc
  change DenseRange (fun v => (1 - saDefect R x * saDefect R x) v)
  simp only [plane_square]
  exact h.comp h L.continuous

theorem plane_dense_F {F : H →L[ℂ] H} (hd : OrbitDense R x)
    (hc : OrbitDense (commutantAlgebra R) x) (he : F*F = 1-saDefect R x*saDefect R x) :
    DenseRange F := by
  have h := plane_square_dense hd hc
  rw [← he] at h
  intro v
  apply closure_mono _ (h v)
  rintro _ ⟨y,rfl⟩
  exact ⟨F y,rfl⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

variable {a b : H →L[ℂ] H}

variable {S : Set (H →L[ℂ] H)}

theorem plane_isometry {F : H →L[ℂ] H} (hd : OrbitDense R x)
    (hc : OrbitDense (commutantAlgebra R) x) (hs : star F = F)
    (he : F*F = 1-saDefect R x*saDefect R x) :
    let L := planeDiff (saProject R x)
    ∃ J : H →L[ℝ] H, (∀ v, J (F v) = L v) ∧
      (∀ v, ‖J v‖ = ‖v‖) ∧ (∀ (c : ℂ) (v : H), J (c • v) = star c • J v) := by
  intro L
  let A := F.restrictScalars ℝ
  have hf : DenseRange A.toLinearMap := plane_dense_F hd hc he
  have hn (v : H) : ‖L v‖ = ‖F v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := azEnergy (saDefect_star R x) hs he v
    linarith only [h,show ‖saDefect R x v‖^2+‖L v‖^2 = ‖v‖^2 from plane_norm_sq R x v]
  have hb : ∃ c : ℝ, ∀ v, ‖L.toLinearMap v‖ ≤ c * ‖A.toLinearMap v‖ :=
    ⟨1,fun v => by rw [one_mul]; exact (hn v).le⟩
  let J := L.toLinearMap.extendOfNorm A.toLinearMap
  have hj (v : H) : J (F v) = L v := LinearMap.extendOfNorm_eq hf hb v
  refine ⟨J,hj,?_,?_⟩
  · intro v
    apply DenseRange.induction_on (plane_dense_F hd hc he)
      (p := fun y => ‖J y‖ = ‖y‖) v (isClosed_eq J.continuous.norm continuous_id.norm)
    intro y
    rw [hj,hn]
  · intro c v
    apply DenseRange.induction_on (plane_dense_F hd hc he)
      (p := fun y => J (c • y) = star c • J y) v (isClosed_eq (by fun_prop) (by fun_prop))
    intro y
    rw [← map_smul F,hj,hj]
    exact planeDiff_conj _ _ _

theorem plane_operators {F : H →L[ℂ] H} {J : H →L[ℝ] H}
    (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x)
    (he : F*F = 1-saDefect R x*saDefect R x) (hm : Commute F (saDefect R x))
    (hl : RealComm (planeDiff (saProject R x)) F)
    (hj : ∀ v, J (F v) = planeDiff (saProject R x) v) :
    let L := planeDiff (saProject R x)
    let D := saDefect R x
    (∀ v, F (J v) = L v) ∧ (∀ v, J (J v) = v) ∧ (∀ v, J (D v) = -D (J v)) := by
  intro L D
  have hf := plane_dense_F hd hc he
  have h (v : H) : F (J v) = L v := by
    apply hf.induction_on (p := fun w => F (J w) = L w) v (isClosed_eq (by fun_prop) (by fun_prop))
    intro y
    rw [hj]
    exact (hl y).symm
  refine ⟨h,?_,?_⟩
  · intro v
    apply (plane_square_dense hd hc).induction_on (p := fun w => J (J w) = w) v
      (isClosed_eq (by fun_prop) continuous_id)
    intro y
    rw [← he,mul_apply_eq_comp,hj,hl _ ,hj,← plane_square,← he,mul_apply_eq_comp]
  · intro v
    apply hf.induction_on (p := fun w => J (D w) = -D (J w)) v
      (isClosed_eq (by fun_prop) (by fun_prop))
    intro y
    have hD : D (F y) = F (D y) := DFunLike.congr_fun hm.eq.symm y
    rw [hD,hj,hj,eq_neg_iff_add_eq_zero,add_comm]
    exact (plane_energy R x y).2

end PureSW
end