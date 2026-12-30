import SWStart.RealCompression

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {P : H →L[ℝ] H}

def saPlane (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℝ H :=
  (saVectors R x).topologicalClosure

instance planeComplete (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    CompleteSpace (saPlane R x) :=
  (saVectors R x).isClosed_topologicalClosure.completeSpace_coe

def saProject (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : H →L[ℝ] H :=
  (saPlane R x).starProjection

omit [CompleteSpace H] in
theorem real_map_expand (P : H →L[ℝ] H) (c : ℂ) (v : H) :
    P (c • v) = (c.re : ℂ) • P v + (c.im : ℂ) • P (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im c,add_smul,mul_smul]
  simp only [Complex.coe_smul,map_add,map_smul]

def planeSum (P : H →L[ℝ] H) : H →L[ℂ] H where
  toFun z := P z - Complex.I • P (Complex.I • z)
  map_add' := by intros; simp only [map_add,smul_add]; abel
  map_smul' c v := by
    rw [RingHom.id_apply,smul_comm Complex.I c,real_map_expand,real_map_expand P c,
      smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,map_neg]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> ring_nf
    simp [Complex.I_sq]
  cont := by fun_prop

def planeDiff (P : H →L[ℝ] H) : H →L[ℝ] H where
  toFun z := P z + Complex.I • P (Complex.I • z)
  map_add' := by intros; simp only [map_add,smul_add]; abel
  map_smul' c v := by
    rw [RingHom.id_apply,smul_comm Complex.I c,map_smul,map_smul,smul_comm Complex.I c,smul_add]
  cont := by fun_prop

omit [CompleteSpace H] in
theorem planeDiff_conj (P : H →L[ℝ] H) (c : ℂ) (v : H) :
    planeDiff P (c • v) = star c • planeDiff P v := by
  change P (c • v) + Complex.I • P (Complex.I • c • v) =
    star c • (P v + Complex.I • P (Complex.I • v))
  rw [smul_comm Complex.I c,real_map_expand,real_map_expand P c,
    smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,map_neg]
  conv_rhs => rw [← Complex.re_add_im c,Complex.star_def,map_add,map_mul,
    Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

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

theorem saProject_fixed (x : H) (ha : a ∈ R) (hs : star a = a) :
    saProject R x (a x) = a x :=
  Submodule.starProjection_eq_self_iff.mpr
    ((saVectors R x).le_topologicalClosure ⟨a,ha,hs,rfl⟩)

theorem saProject_perp (x : H) (hb : b ∈ commutantAlgebra R) (ht : star b = b) :
    saProject R x (Complex.I • b x) = 0 := by
  have h (v : H) (hv : v ∈ saVectors R x) : ⟪v,Complex.I • b x⟫_ℝ = 0 := by
    obtain ⟨a,ha,hs,rfl⟩ := hv
    have he : (⟪a x,b x⟫_ℂ).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      rw [inner_conj_symm,adj_pair b,adj_pair a,ht,hs,← mul_apply_eq_comp b,
        (commutant_iff.mp hb _ ha).eq,mul_apply_eq_comp]
    rw [real_inner_eq_re_inner ℂ,inner_smul_right]
    exact (Complex.I_mul_re _).trans (by rw [he,neg_zero])
  have hh : ∀ v ∈ saPlane R x, ⟪v,Complex.I • b x⟫_ℝ = 0 := by
    intro v hv
    change v ∈ (saVectors R x).topologicalClosure at hv
    apply closure_minimal (s := (saVectors R x : Set H))
      (t := {v : H | ⟪v,Complex.I • b x⟫_ℝ = 0})
      (fun _ hu => h _ hu) (isClosed_eq (by fun_prop) continuous_const)
    rwa [← Submodule.topologicalClosure_coe]
  have hz := hh _ ((saPlane R x).starProjection_apply_mem (Complex.I • b x))
  rw [← inner_project_real ((saPlane R x).starProjection_apply_mem _),
    real_inner_self_eq_norm_sq] at hz
  unfold saProject
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((saPlane R x).starProjection (Complex.I • b x))])

theorem saProject_one (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    saProject R x x = x ∧ saProject R x (Complex.I • x) = 0 := by
  constructor
  · simpa using saProject_fixed x R.one_mem (star_one _)
  · simpa using saProject_perp x (commutantAlgebra R).one_mem (star_one _)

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

theorem sa_decompose (ha : a ∈ R) :
    ∃ u ∈ R, ∃ v ∈ R, star u = u ∧ star v = v ∧ a = u + Complex.I • v := by
  let t : R := ⟨a,ha⟩
  have h := congrArg (fun b : R => b.val) (realPart_add_I_smul_imaginaryPart t)
  exact ⟨(ℜ t).val.val,(ℜ t).val.property,(ℑ t).val.val,(ℑ t).val.property,
    congrArg (fun b : R => b.val) (ℜ t).property.star_eq,
    congrArg (fun b : R => b.val) (ℑ t).property.star_eq,h.symm⟩

omit [CompleteSpace H] in
theorem planeDiff_fixed {v : H} (h : P v = v) :
    planeDiff P v = v + v - planeSum P v := by
  change P v + Complex.I • P (Complex.I • v) = v+v-(P v-Complex.I • P (Complex.I • v))
  rw [h]; abel

omit [CompleteSpace H] in
theorem planeDiff_perp {v : H} (h : P (Complex.I • v) = 0) :
    planeDiff P v = planeSum P v := by
  change P v + Complex.I • P (Complex.I • v) = P v-Complex.I • P (Complex.I • v)
  rw [h,smul_zero,add_zero,sub_zero]

theorem planeDiff_left (x : H) (ha : a ∈ R) :
    planeDiff (saProject R x) (a x) =
      star a x + star a x - planeSum (saProject R x) (star a x) := by
  obtain ⟨u,hu,v,hv,hs,ht,rfl⟩ := sa_decompose ha
  rw [star_add,star_smul,hs,ht,add_apply,smul_apply,add_apply,smul_apply,
    map_add,planeDiff_conj,planeDiff_fixed (saProject_fixed x hu hs),
    planeDiff_fixed (saProject_fixed x hv ht),map_add,map_smul]
  module

theorem planeDiff_right (x : H) (hb : b ∈ commutantAlgebra R) :
    planeDiff (saProject R x) (b x) = planeSum (saProject R x) (star b x) := by
  obtain ⟨u,hu,v,hv,hs,ht,rfl⟩ := sa_decompose hb
  rw [star_add,star_smul,hs,ht,add_apply,smul_apply,add_apply,smul_apply,
    map_add,planeDiff_conj,planeDiff_perp (saProject_perp x hu hs),
    planeDiff_perp (saProject_perp x hv ht),map_add,map_smul]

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

theorem real_project_swap (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x u v : H) :
    ⟪u,saProject R x v⟫_ℝ = ⟪saProject R x u,v⟫_ℝ := by
  unfold saProject
  rw [← inner_project_real ((saPlane R x).starProjection_apply_mem u),
    real_inner_comm _ u,← inner_project_real ((saPlane R x).starProjection_apply_mem v),
    real_inner_comm]

omit [CompleteSpace H] in
theorem real_inner_swap_I (u v : H) :
    ⟪Complex.I • u,v⟫_ℝ = -⟪u,Complex.I • v⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,
    inner_smul_right,Complex.conj_I,neg_mul,map_neg]

omit [CompleteSpace H] in
theorem real_inner_to_im (u v : H) :
    ⟪Complex.I • u,v⟫_ℝ = (⟪u,v⟫_ℂ).im := by
  rw [real_inner_swap_I,real_inner_eq_re_inner ℂ,inner_smul_right]
  exact (congrArg Neg.neg (Complex.I_mul_re _)).trans (neg_neg _)

theorem real_project_swap_I (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x u v : H) :
    ⟪u,Complex.I • saProject R x (Complex.I • v)⟫_ℝ =
    ⟪Complex.I • saProject R x (Complex.I • u),v⟫_ℝ := by
  rw [real_inner_swap_I,← real_project_swap,real_inner_swap_I,neg_neg]

theorem planeSum_symmetric (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x u v : H) :
    ⟪u,planeSum (saProject R x) v⟫_ℂ = ⟪planeSum (saProject R x) u,v⟫_ℂ := by
  let P := saProject R x
  have h (w : H) : ⟪w,planeSum P v⟫_ℝ = ⟪planeSum P w,v⟫_ℝ := by
    change ⟪w,P v - Complex.I • P (Complex.I • v)⟫_ℝ =
      ⟪P w - Complex.I • P (Complex.I • w),v⟫_ℝ
    unfold P
    rw [inner_sub_left,inner_sub_right,real_project_swap,real_project_swap_I]
  apply Complex.ext
  · have hh := h u
    rwa [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at hh
  · rw [← real_inner_to_im,← real_inner_to_im,← map_smul]
    exact h _

theorem planeSum_star (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    star (planeSum (saProject R x)) = planeSum (saProject R x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [← adj_pair,planeSum_symmetric]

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

theorem planeDiff_real_symm (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x u v : H) :
    ⟪u,planeDiff (saProject R x) v⟫_ℝ = ⟪planeDiff (saProject R x) u,v⟫_ℝ := by
  let P := saProject R x
  change ⟪u,P v + Complex.I • P (Complex.I • v)⟫_ℝ =
    ⟪P u + Complex.I • P (Complex.I • u),v⟫_ℝ
  unfold P
  rw [inner_add_left,inner_add_right,real_project_swap,real_project_swap_I]

theorem planeDiff_symm (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x u v : H) :
    ⟪planeDiff (saProject R x) u,v⟫_ℂ = ⟪planeDiff (saProject R x) v,u⟫_ℂ := by
  apply Complex.ext
  · have h := planeDiff_real_symm R x u v
    rw [real_inner_comm _ u] at h
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at h
    exact h.symm
  · rw [← real_inner_to_im,← real_inner_to_im,real_inner_swap_I,← planeDiff_real_symm,
      planeDiff_conj,Complex.star_def,Complex.conj_I,neg_smul,inner_neg_right,neg_neg,
      real_inner_comm]

theorem sa_project_characterize {a : H →L[ℂ] H} (ha : a ∈ R) (hs : star a = a)
    (h : ∀ T ∈ R, star T = T → ⟪T x,y⟫_ℝ = ⟪T x,a x⟫_ℝ) :
    saProject R x y = a x := by
  unfold saProject
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (show a x ∈ saPlane R x from (saVectors R x).le_topologicalClosure ⟨a,ha,hs,rfl⟩)
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  apply closure_minimal (s := (saVectors R x : Set H))
    (t := {v : H | ⟪v,y-a x⟫_ℝ = 0}) _ (isClosed_eq (by fun_prop) continuous_const)
    (by rwa [← Submodule.topologicalClosure_coe])
  rintro _ ⟨T,hT,hT',rfl⟩
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (h _ hT hT'))

end PureSW
end