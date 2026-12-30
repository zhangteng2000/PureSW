import SWStart.ModConj

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
/-- An embedding preserving vectors obtained from self-adjoint elements on both sides. -/
def KrSaLift (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (X : K) (E : H →L[ℂ] K) : Prop :=
  ∀ a ∈ R, star a=a → ∃ A ∈ M, star A=A ∧ A X=E (a x)

theorem KrSaLift.plane {E : H →L[ℂ] K} (h : KrSaLift R x M X E)
    (v : H) (hv : v ∈ saPlane R x) : E v ∈ saPlane M X := by
  refine closure_minimal (s := (saVectors R x : Set H))
    (t := E ⁻¹' (saPlane M X : Set K)) ?_
    ((saVectors M X).isClosed_topologicalClosure.preimage E.continuous) hv
  rintro _ ⟨a,ha,hs,rfl⟩
  obtain ⟨A,hA,hA',he⟩ := h a ha hs
  exact (saVectors M X).le_topologicalClosure ⟨A,hA,hA',he.symm⟩

theorem kr_saProject {E : H →L[ℂ] K} (h : KrSaLift R x M X E)
    (h' : KrSaLift M X R x E.adjoint) (v : H) :
    saProject M X (E v)=E (saProject R x v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.plane _ ((saPlane R x).starProjection_apply_mem v))
  intro w hw
  rw [← map_sub,real_inner_eq_re_inner ℂ,← ContinuousLinearMap.adjoint_inner_right,
    ← real_inner_eq_re_inner ℂ,real_inner_comm]
  exact (saPlane R x).sub_starProjection_mem_orthogonal v _ (h'.plane w hw)

theorem kr_defect {E : H →L[ℂ] K} (h : KrSaLift R x M X E)
    (h' : KrSaLift M X R x E.adjoint) (v : H) :
    saDefect M X (E v)=E (saDefect R x v) ∧
      planeDiff (saProject M X) (E v)=E (planeDiff (saProject R x) v) := by
  have he : flipPlane (saProject M X) (E v)=E (flipPlane (saProject R x) v) := by
    change -(Complex.I • saProject M X (Complex.I • E v)) =
      E (-(Complex.I • saProject R x (Complex.I • v)))
    rw [← E.map_smul,kr_saProject h h',E.map_neg,E.map_smul]
  rw [saDefect_eq,saDefect_eq,planeDiff_eq,planeDiff_eq,kr_saProject h h',he,
    map_sub,map_add,map_sub]
  exact ⟨rfl,rfl⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
theorem kr_root (d : StandardModular R x) (D : StandardModular M X)
    (E : H →L[ℂ] K) (he : ∀ v, E.adjoint (E v)=v)
    (hd : ∀ v, saDefect M X (E v)=E (saDefect R x v)) (v : H) :
    D.F (E v)=E (d.F v) := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (K →L[ℂ] K) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (K →L[ℂ] K) := CStarAlgebra.spectralOrderedRing _
  let p := E.comp E.adjoint
  have ha (w) : E.adjoint (saDefect M X w)=saDefect R x (E.adjoint w) := by
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right,← saDefect_star M X,← adj_pair,hd,
      ← ContinuousLinearMap.adjoint_inner_right,adj_pair,saDefect_star]
  have hc : Commute (saDefect M X) p := by
    apply ContinuousLinearMap.ext
    intro w
    change saDefect M X (E (E.adjoint w))=E (E.adjoint (saDefect M X w))
    rw [ha,hd]
  have hk : Commute D.F p := by
    have ht : Commute (1-saDefect M X*saDefect M X) p :=
      (Commute.one_left _).sub_left (hc.mul_left hc)
    rw [D.root]
    exact ht.cfcₙ_nnreal NNReal.sqrt
  let G := E.adjoint.comp (D.F.comp E)
  have hG (w) : D.F (E w)=E (G w) := by
    have ht := DFunLike.congr_fun hk.eq (E w)
    change D.F (E (E.adjoint (E w)))=E (E.adjoint (D.F (E w))) at ht
    rw [he] at ht
    exact ht
  have hn : 0≤D.F := by rw [D.root];exact CFC.sqrt_nonneg _
  let W := CFC.sqrt D.F
  have hw : star W=W := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hw' : W*W=D.F := CFC.sqrt_mul_sqrt_self _ hn
  have hg : 0≤G := by
    let V := E.adjoint.comp (W.comp E)
    have hwc : Commute W p := hk.cfcₙ_nnreal NNReal.sqrt
    have hwE (z : H) : W (E z)=E (V z) := by
      have ht := DFunLike.congr_fun hwc.eq (E z)
      change W (E (E.adjoint (E z)))=E (E.adjoint (W (E z))) at ht
      rw [he] at ht
      exact ht
    have hh : star V*V=G := by
      apply ContinuousLinearMap.ext
      intro z
      change V.adjoint (V z)=E.adjoint (D.F (E z))
      rw [show V=E.adjoint.comp (W.comp E) from rfl,
        ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
      change E.adjoint (star W (E (V z)))=_
      rw [hw,← hwE,← mul_apply_eq_comp,hw']
    exact hh ▸ star_mul_self_nonneg V
  have hsq : G*G=1-saDefect R x*saDefect R x := by
    apply ContinuousLinearMap.ext
    intro z
    have ht := DFunLike.congr_fun D.pair.defect (E z)
    rw [mul_apply_eq_comp,hG,hG,sub_apply,one_apply_eq_self,mul_apply_eq_comp,hd,hd,← E.map_sub] at ht
    have h' := congrArg E.adjoint ht
    rw [he,he] at h'
    exact h'
  have h' : d.F=G := by rw [d.root,← hsq,CFC.sqrt_mul_self G hg]
  rw [h',hG]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
theorem kr_restrict_conj (d : StandardModular R x) (D : StandardModular M X)
    (E : H →L[ℂ] K) (he : ∀ v, E.adjoint (E v)=v)
    (hl : KrSaLift R x M X E) (hr : KrSaLift M X R x E.adjoint) (v : H) :
    D.j.J (E v)=E (d.j.J v) := by
  have hd (w) := (kr_defect hl hr w).1
  apply (plane_dense_F d.dense d.codense d.pair.defect).induction_on
    (p := fun w => D.j.J (E w)=E (d.j.J w)) v (isClosed_eq
      (D.j.J.continuous.comp E.continuous) (E.continuous.comp d.j.J.continuous))
  intro w
  rw [← kr_root d D E he hd,D.jf,d.jf,(kr_defect hl hr w).2]

theorem kr_mirror_eq (d : StandardModular R x)
    (ha : a ∈ commutantAlgebra R) (hb : b ∈ R) (h : d.j.J (a x)=b x) :
    d.j.mirror a=b := by
  have he : d.j.mirror a x=b x := by rw [ModConj.apply,d.fixed,h]
  apply ContinuousLinearMap.ext
  intro z
  apply DenseRange.induction_on d.codense (p := fun w => d.j.mirror a w=b w) z
    (isClosed_eq (d.j.mirror a).continuous b.continuous)
  intro c
  change d.j.mirror a (c.val x)=b (c.val x)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp b,(commutant_iff.mp c.property _ hb).eq.symm,
    (commutant_iff.mp c.property _ (d.mirror_right _ ha)).eq.symm,
    mul_apply_eq_comp,mul_apply_eq_comp,he]

end PureSW
end
