import SWStart.PolarPlane
import SWStart.ModCalc

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

structure ModConj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  J : H →L[ℝ] H
  invol (v : H) : J (J v) = v
  norm (v : H) : ‖J v‖ = ‖v‖
  conj (c : ℂ) (v : H) : J (c • v) = star c • J v

variable (j : ModConj H)

omit [CompleteSpace H] in
theorem ModConj.swap (u v : H) : ⟪j.J u,v⟫_ℂ = ⟪j.J v,u⟫_ℂ := by
  let T : H →ₗᵢ[ℝ] H := ⟨j.J.toLinearMap,j.norm⟩
  have h (v : H) : ⟪j.J u,v⟫_ℝ = ⟪j.J v,u⟫_ℝ := by
    have hh : ⟪j.J u,j.J (j.J v)⟫_ℝ = ⟪u,j.J v⟫_ℝ := T.inner_map_map u (j.J v)
    rwa [j.invol,real_inner_comm _ u] at hh
  apply Complex.ext
  · have he := h v
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at he
    exact he
  · rw [← real_inner_to_im,← real_inner_to_im,real_inner_swap_I,h,j.conj,
      Complex.star_def,Complex.conj_I,neg_smul,inner_neg_left,neg_neg]

omit [CompleteSpace H] in
theorem ModConj.swap' (u v : H) : ⟪u,j.J v⟫_ℂ = ⟪v,j.J u⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (j.swap v u)

def ModConj.mirror (a : H →L[ℂ] H) : H →L[ℂ] H where
  toFun v := j.J (a (j.J v))
  map_add' := by intros; simp only [map_add]
  map_smul' c v := by rw [RingHom.id_apply,j.conj,map_smul,j.conj,star_star]
  cont := by fun_prop

omit [CompleteSpace H] in
theorem ModConj.apply (a : H →L[ℂ] H) (v : H) :
    j.mirror a v = j.J (a (j.J v)) := rfl

omit [CompleteSpace H] in
theorem ModConj.mul (a b : H →L[ℂ] H) : j.mirror (a*b) = j.mirror a * j.mirror b := by
  ext v
  rw [mul_apply_eq_comp,j.apply,j.apply,j.apply,j.invol,mul_apply_eq_comp]

omit [CompleteSpace H] in
theorem ModConj.twice (a : H →L[ℂ] H) : j.mirror (j.mirror a) = a := by
  apply ContinuousLinearMap.ext
  intro v
  rw [j.apply,j.apply,j.invol,j.invol]

theorem ModConj.star_mirror (a : H →L[ℂ] H) : star (j.mirror a) = j.mirror (star a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [← adj_pair,j.apply,j.apply,j.swap _ v,j.swap',adj_pair (star a),star_star]

omit [CompleteSpace H] in
theorem ModConj.mirror_norm (a : H →L[ℂ] H) : ‖j.mirror a‖ = ‖a‖ := by
  have h (b : H →L[ℂ] H) : ‖j.mirror b‖ ≤ ‖b‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [j.apply,j.norm]
    exact (b.le_opNorm _).trans_eq (by rw [j.norm])
  exact le_antisymm (h a) (by simpa only [j.twice] using h (j.mirror a))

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

theorem plane_unit (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    saDefect R x x = 0 ∧ planeDiff (saProject R x) x = x := by
  have e : flipPlane (saProject R x) x = 0 := by
    change -(Complex.I • saProject R x (Complex.I • x)) = 0
    rw [(saProject_one R x).2,smul_zero,neg_zero]
  rw [planeDiff_eq,saDefect_eq,e,(saProject_one R x).1,add_zero,sub_self,sub_zero]
  exact ⟨rfl,rfl⟩

theorem plane_root_unit {F : H →L[ℂ] H}
    (he : F*F = 1-saDefect R x * saDefect R x)
    (hp : ∀ y, 0 ≤ qv F y) : F x = x := by
  have hx : F (F x) = x := by
    rw [← mul_apply_eq_comp,he,sub_apply,mul_apply_eq_comp,(plane_unit R x).1,
      map_zero,sub_zero,one_apply_eq_self]
  have h := hp (F x - x)
  have e : F (F x - x) = -(F x - x) := by rw [map_sub,hx,neg_sub]
  rw [qv,e,inner_neg_right,map_neg,inner_self_eq_norm_sq] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

structure PlaneData (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) where
  F : H →L[ℂ] H
  j : ModConj H
  pair : AzPair (saDefect R x) F
  root : let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
         let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
         F = CFC.sqrt (1-saDefect R x * saDefect R x)
  fixed : j.J x = x
  jf (v : H) : j.J (F v) = planeDiff (saProject R x) v
  fj (v : H) : F (j.J v) = planeDiff (saProject R x) v
  jd (v : H) : j.J (saDefect R x v) = -saDefect R x (j.J v)

theorem plane_data_exists (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x) :
    Nonempty (PlaneData R x) := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨F,hF,he,hm,hl,hr,_⟩ := plane_root R x
  obtain ⟨J,hj,hn,hc'⟩ := plane_isometry hd hc hF he
  obtain ⟨hf,hi,hD⟩ := plane_operators hd hc he hm hl hj
  have hp : 0 ≤ F := hr.symm ▸ CFC.sqrt_nonneg _
  have hv (v : H) : 0 ≤ qv F v := by
    have h := qv_squares (CFC.sqrt F) v
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp] at h
  have hx := hj x
  rw [plane_root_unit he hv,(plane_unit R x).2] at hx
  exact ⟨⟨F,⟨J,hi,hn,hc'⟩,⟨saDefect_star R x,hF,he,hm⟩,hr,hx,hj,hf,hD⟩⟩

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

theorem PlaneData.azInput (d : PlaneData (StarSubalgebra.centralizer ℂ S) x)
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (ht : star b = b) (hn : ‖b‖ ≤ 1) :
    AzInput (saDefect (StarSubalgebra.centralizer ℂ S) x) d.F (d.j.mirror b) S := by
  intro t
  obtain ⟨a,ha,_,_,he⟩ := solve_planeEquation hc hb ht hn t
  refine ⟨a,ha,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,d.j.apply,d.jf,d.fj]
  exact (he v).symm

theorem PlaneData.azCoeff (d : PlaneData (StarSubalgebra.centralizer ℂ S) x)
    (hd : OrbitDense (StarSubalgebra.centralizer ℂ S) x)
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (ht : star b = b) (hn : ‖b‖ ≤ 1) (n : ℕ) :
    PureSW.azCoeff d.pair (d.j.mirror b) n ∈ StarSubalgebra.centralizer ℂ S :=
  azCoeffMem d.pair (plane_square_injective hd hc) (d.azInput hc hb ht hn) n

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable (d : PlaneData R x)

theorem PlaneData.interchange (v : H) :
    planeDiff (saProject R x) (d.j.J v) = d.j.J (planeDiff (saProject R x) v) := by
  rw [← d.fj,d.j.invol,← d.jf,d.j.invol]

theorem PlaneData.perp (hb : b ∈ R) (ht : star b = b) :
    saProject R x (Complex.I • d.j.J (b x)) = 0 := by
  have h := d.interchange (b x)
  rw [saDefect_left x hb,ht,sub_apply,one_apply_eq_self,map_sub,d.jd,sub_neg_eq_add,
    saDefect_eq,planeDiff_eq] at h
  let P := saProject R x
  let Q := flipPlane P
  let v := d.j.J (b x)
  have h' : (2:ℂ) • Q v = 0 := by
    calc
      _ = (v+(P v+Q v-v))-(P v-Q v) := by rw [two_smul]; abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have h'' := (smul_eq_zero.mp h').resolve_left (by norm_num)
  change -(Complex.I • saProject R x (Complex.I • d.j.J (b x))) = 0 at h''
  exact (smul_eq_zero.mp (neg_eq_zero.mp h'')).resolve_left Complex.I_ne_zero

theorem PlaneData.real_pair (ha : a ∈ R) (hs : star a = a)
    (hb : b ∈ R) (ht : star b = b) :
    ⟪a x,d.j.J (b x)⟫_ℂ = ⟪d.j.J (b x),a x⟫_ℂ := by
  have h : ⟪a x,Complex.I • d.j.J (b x)⟫_ℝ = 0 := by
    rw [← saProject_fixed x ha hs,← real_project_swap,d.perp hb ht,inner_zero_right]
  rw [real_inner_eq_re_inner ℂ,inner_smul_right] at h
  have hi : (⟪a x,d.j.J (b x)⟫_ℂ).im = 0 := by
    change (Complex.I * ⟪a x,d.j.J (b x)⟫_ℂ).re = 0 at h
    rwa [Complex.I_mul_re,neg_eq_zero] at h
  exact ((Complex.conj_eq_iff_im.mpr hi).symm.trans (inner_conj_symm _ _))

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable (d : PlaneData R x)

theorem PlaneData.pair_adjoint (ha : a ∈ R) (hb : b ∈ R) (ht : star b = b) :
    ⟪star a x,d.j.J (b x)⟫_ℂ = ⟪d.j.J (a x),b x⟫_ℂ := by
  have h (v) (hv : v ∈ R) (hs : star v = v) :
      ⟪v x,d.j.J (b x)⟫_ℂ = ⟪d.j.J (v x),b x⟫_ℂ :=
    (d.real_pair hv hs hb ht).trans (d.j.swap _ _)
  obtain ⟨u,hu,v,hv,hs,hs',rfl⟩ := sa_decompose ha
  rw [star_add,star_smul,hs,hs',add_apply,smul_apply,add_apply,smul_apply,map_add,d.j.conj,
    inner_add_left,inner_smul_left,inner_add_left,inner_smul_left,h _ hu hs,h _ hv hs']

theorem PlaneData.mirror_on_unit
    (hc : OrbitDense (commutantAlgebra R) x)
    (hm : ∀ w ∈ commutantAlgebra R, d.j.mirror w ∈ R)
    (ha : a ∈ R) (hs : star a = a) (hb : b ∈ R) (ht : star b = b) :
    a (d.j.mirror b x) = d.j.mirror b (a x) := by
  apply sub_eq_zero.mp
  apply hc.ext
  intro w hw
  rw [inner_sub_right,inner_zero_right,sub_eq_zero]
  have e := d.pair_adjoint (R.mul_mem hb (hm w hw)) ha hs
  rw [star_mul,ht,mul_apply_eq_comp,adj_pair (star (d.j.mirror w)),star_star,
    mul_apply_eq_comp] at e
  calc
    _ = ⟪a (w x),d.j.J (b x)⟫_ℂ := by
      rw [d.j.apply,d.fixed,adj_pair a,hs]
    _ = ⟪b x,d.j.J (w (a x))⟫_ℂ := by
      rw [← mul_apply_eq_comp,← (commutant_iff.mp hw _ ha).eq,mul_apply_eq_comp,d.j.swap']
    _ = ⟪b x,d.j.mirror w (d.j.J (a x))⟫_ℂ := by rw [d.j.apply,d.j.invol]
    _ = ⟪d.j.mirror b (w x),a x⟫_ℂ := by rw [e,d.j.apply w,d.fixed,d.j.apply]
    _ = _ := by rw [adj_pair (d.j.mirror b),d.j.star_mirror,ht]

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable (d : PlaneData R x)

theorem PlaneData.mirror_sa
    (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x)
    (hm : ∀ w ∈ commutantAlgebra R, d.j.mirror w ∈ R)
    (hb : b ∈ R) (ht : star b = b) : d.j.mirror b ∈ commutantAlgebra R := by
  have h (a) (ha : a ∈ R) : a (d.j.mirror b x) = d.j.mirror b (a x) := by
    obtain ⟨u,hu,v,hv,hs,hs',rfl⟩ := sa_decompose ha
    rw [add_apply,add_apply,smul_apply,smul_apply,map_add,map_smul,
      d.mirror_on_unit hc hm hu hs hb ht,d.mirror_on_unit hc hm hv hs' hb ht]
  apply commutant_iff.mpr
  intro a ha
  change d.j.mirror b * a = a * d.j.mirror b
  apply ContinuousLinearMap.ext
  intro v
  apply DenseRange.induction_on hd
    (p := fun w => (d.j.mirror b*a) w = (a*d.j.mirror b) w) v
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro c
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← mul_apply_eq_comp a c.val,
      ← h _ (R.mul_mem ha c.property),← h _ c.property,mul_apply_eq_comp]

theorem PlaneData.mirror_mem
    (hd : OrbitDense R x) (hc : OrbitDense (commutantAlgebra R) x)
    (hm : ∀ w ∈ commutantAlgebra R, d.j.mirror w ∈ R)
    (hb : b ∈ R) : d.j.mirror b ∈ commutantAlgebra R := by
  obtain ⟨u,hu,v,hv,hs,hs',rfl⟩ := sa_decompose hb
  have h : d.j.mirror (u+Complex.I • v) =
      d.j.mirror u + star Complex.I • d.j.mirror v := by
    apply ContinuousLinearMap.ext
    intro w
    rw [d.j.apply,add_apply,smul_apply,map_add,d.j.conj,add_apply,smul_apply,d.j.apply,d.j.apply]
  rw [h]
  exact (commutantAlgebra R).add_mem (d.mirror_sa hd hc hm hu hs)
    ((commutantAlgebra R).smul_mem (d.mirror_sa hd hc hm hv hs') _)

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable (d : PlaneData R x)

omit [CompleteSpace H] in
theorem ModConj.mirror_add (j : ModConj H) (a b : H →L[ℂ] H) :
    j.mirror (a+b) = j.mirror a + j.mirror b := by
  apply ContinuousLinearMap.ext
  intro w
  rw [j.apply,add_apply,map_add,add_apply,j.apply,j.apply]

omit [CompleteSpace H] in
theorem ModConj.mirror_smul (j : ModConj H) (c : ℂ) (a : H →L[ℂ] H) :
    j.mirror (c • a) = star c • j.mirror a := by
  apply ContinuousLinearMap.ext
  intro w
  rw [j.apply,smul_apply,j.conj,smul_apply,j.apply]

def AzRecovery (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∀ (D F C : H →L[ℂ] H) (S : Set (H →L[ℂ] H)), AzPair D F →
    Function.Injective (1-D*D : H →L[ℂ] H) → AzInput D F C S →
    ∀ (m : AzCalculus D F) (s : ℝ), m.U s * C * star (m.U s) ∈ StarSubalgebra.centralizer ℂ S

theorem PlaneData.az_mirror_mem (h : AzRecovery H)
    (d : PlaneData (StarSubalgebra.centralizer ℂ S) x)
    (hd : OrbitDense (StarSubalgebra.centralizer ℂ S) x)
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (m : AzCalculus (saDefect (StarSubalgebra.centralizer ℂ S) x) d.F) (s : ℝ)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) :
    m.U s * d.j.mirror b * star (m.U s) ∈ StarSubalgebra.centralizer ℂ S := by
  let R := StarSubalgebra.centralizer ℂ S
  let u := m.U s
  have ext (a) (ha : a ∈ commutantAlgebra R) (hs : star a = a) : u*d.j.mirror a*star u ∈ R := by
    by_cases h₀ : ‖a‖ = 0
    · rw [norm_eq_zero.mp h₀]
      have hz : d.j.mirror 0 = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [d.j.apply,zero_apply,map_zero,zero_apply]
      rw [hz,mul_zero,zero_mul]
      exact R.zero_mem
    let c := (‖a‖ : ℂ)
    have hne : c ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
    have e : star c = c := Complex.conj_ofReal _
    have ht : star (c⁻¹ • a) = c⁻¹ • a := by rw [star_smul,star_inv₀,e,hs]
    have hn : ‖c⁻¹ • a‖ ≤ 1 := by
      rw [norm_smul,norm_inv,show ‖c‖ = ‖a‖ by simp [c],inv_mul_cancel₀ h₀]
    have ht' := h _ _ _ _ d.pair (plane_square_injective hd hc)
      (d.azInput hc ((commutantAlgebra R).smul_mem ha c⁻¹) ht hn) m s
    have he := R.smul_mem ht' c
    rwa [d.j.mirror_smul,star_inv₀,e,mul_smul_comm,smul_mul_assoc,smul_inv_smul₀ hne] at he
  obtain ⟨a,ha,c,hc',hs,ht,rfl⟩ := sa_decompose hb
  rw [d.j.mirror_add,d.j.mirror_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  exact R.add_mem (ext _ ha hs) (R.smul_mem (ext _ hc' ht) _)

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
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

structure StandardModular (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) extends PlaneData R x where
  m : AzCalculus (saDefect R x) F
  dense : OrbitDense R x
  codense : OrbitDense (commutantAlgebra R) x
  mirror_left : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R
  mirror_right : ∀ b ∈ commutantAlgebra R, j.mirror b ∈ R
  stable : ∀ s : ℝ, ∀ a ∈ R, m.U s * a * star (m.U s) ∈ R

theorem standard_modular_of_recovery (h : AzRecovery H)
    (hd : OrbitDense (StarSubalgebra.centralizer ℂ S) x)
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x) :
    Nonempty (StandardModular (StarSubalgebra.centralizer ℂ S) x) := by
  let R := StarSubalgebra.centralizer ℂ S
  obtain ⟨d⟩ := plane_data_exists hd hc
  obtain ⟨m⟩ := azCalculus_exists d.pair.dstar (saDefect_bound R x)
    (plane_square_injective hd hc) d.root
  have h₁ (b) (hb : b ∈ commutantAlgebra R) : d.j.mirror b ∈ R := by
    have he := d.az_mirror_mem h hd hc m 0 hb
    rwa [m.U_zero,star_one,one_mul,mul_one] at he
  have h₂ (a) (ha : a ∈ R) : d.j.mirror a ∈ commutantAlgebra R :=
    d.mirror_mem hd hc h₁ ha
  refine ⟨⟨d,m,hd,hc,h₂,h₁,?_⟩⟩
  intro s a ha
  have he := d.az_mirror_mem h hd hc m s (h₂ a ha)
  rwa [d.j.twice] at he

end PureSW
end
