import SWStart.RealPlanes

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

theorem project_opposite (x : H)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) (hs : star b = b) :
    ∃ a ∈ StarSubalgebra.centralizer ℂ S, star a = a ∧
      planeDiff (saProject (StarSubalgebra.centralizer ℂ S) x) (b x) = a x := by
  let R := StarSubalgebra.centralizer ℂ S
  let c := ‖b‖+1
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c⁻¹ • b ∈ commutantAlgebra R := by
    rw [← Complex.coe_smul]
    exact (commutantAlgebra R).smul_mem hb _
  have h₂ : ‖c⁻¹ • b‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),inv_mul_le_iff₀ hc,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨a,ha,ha',_,he⟩ := solve_real_compression 1 (by simp) x h₁ h₂
  have h : saProject R x ((c⁻¹ • b) x) = a x :=
    sa_project_characterize ha ha' fun T hT hT' => by simpa using he T hT hT'
  refine ⟨c • a,?_,by rw [star_smul,star_trivial,ha'],?_⟩
  · rw [← Complex.coe_smul]
    exact R.smul_mem ha _
  · change saProject R x (b x) + Complex.I • saProject R x (Complex.I • b x) = _
    rw [saProject_perp x hb hs,smul_zero,add_zero,smul_apply,← h,smul_apply,
      map_smul,smul_inv_smul₀ hc.ne']

theorem exchange_opposite (x : H)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) :
    ∃ a ∈ StarSubalgebra.centralizer ℂ S,
      planeDiff (saProject (StarSubalgebra.centralizer ℂ S) x) (b x) = a x ∧
      planeDiff (saProject (StarSubalgebra.centralizer ℂ S) x) (star b x) = star a x := by
  let R := StarSubalgebra.centralizer ℂ S
  obtain ⟨u,hu,v,hv,hs,ht,rfl⟩ := sa_decompose hb
  obtain ⟨w,hw,hw',he⟩ := project_opposite x hu hs
  obtain ⟨z,hz,hz',hf⟩ := project_opposite x hv ht
  refine ⟨w+star Complex.I • z,R.add_mem hw (R.smul_mem hz _),?_,?_⟩
  · rw [add_apply,smul_apply,map_add,planeDiff_conj,he,hf,add_apply,smul_apply]
  · rw [star_add,star_smul,hs,ht,add_apply,smul_apply,map_add,planeDiff_conj,star_star,
      he,hf,star_add,star_smul,star_star,hw',hz',add_apply,smul_apply]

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

theorem opposite_conj (x : H) (hb : b ∈ commutantAlgebra R) (ht : star b = b)
    (ha : a ∈ R) (hs : star a = a) :
    star ⟪a x,b x⟫_ℂ = ⟪a x,b x⟫_ℂ := by
  rw [Complex.star_def,inner_conj_symm,adj_pair b,adj_pair a,ht,hs,← mul_apply_eq_comp b,
    (commutant_iff.mp hb _ ha).eq,mul_apply_eq_comp]

theorem complex_swap_test (c : ℂ) (hb : b ∈ commutantAlgebra R) (ht : star b = b)
    (he : ∀ T ∈ R, star T = T → ⟪T x,b x⟫_ℝ = ⟪T x,c • a x⟫_ℝ)
    {T : H →L[ℂ] H} (hT : T ∈ R) :
    2*⟪T x,b x⟫_ℂ = c*⟪T x,a x⟫_ℂ + star c*⟪a x,star T x⟫_ℂ := by
  have h (u) (hu : u ∈ R) (hs : star u = u) :
      2*⟪u x,b x⟫_ℂ = c*⟪u x,a x⟫_ℂ + star c*⟪a x,u x⟫_ℂ := by
    have h' := he u hu hs
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_right] at h'
    have aux (w : ℂ) : w + star w = (2 : ℂ) * w.re := by
      apply Complex.ext <;> simp <;> ring
    have hh := aux ⟪u x,b x⟫_ℂ
    rw [opposite_conj x hb ht hu hs,← two_mul,show (⟪u x,b x⟫_ℂ).re =
      (c*⟪u x,a x⟫_ℂ).re from h',← aux,star_mul,Complex.star_def,inner_conj_symm] at hh
    exact hh.trans (by rw [Complex.star_def]; ring)
  obtain ⟨u,hu,v,hv,hs,ht',rfl⟩ := sa_decompose hT
  rw [star_add,star_smul,hs,ht',add_apply,smul_apply,add_apply,smul_apply,
    inner_add_left,inner_smul_left,inner_add_left,inner_smul_left,inner_add_right,
    inner_smul_right,mul_add, h _ hu hs,← mul_assoc 2,mul_comm (2:ℂ) _,mul_assoc _ (2:ℂ),
    h _ hv ht']
  rw [Complex.star_def]
  ring

theorem complex_swap_coeff (c : ℂ) (hb : b ∈ commutantAlgebra R) (ht : star b = b)
    (he : ∀ T ∈ R, star T = T → ⟪T x,b x⟫_ℝ = ⟪T x,c • a x⟫_ℝ)
    {u v : H →L[ℂ] H} (hu : u ∈ R) (hv : v ∈ R) :
    2*⟪u x,b (v x)⟫_ℂ = c*⟪u x,v (a x)⟫_ℂ + star c*⟪u (a x),v x⟫_ℂ := by
  have h := complex_swap_test c hb ht he (R.mul_mem (show star v ∈ R from star_mem hv) hu)
  rw [star_mul,star_star,mul_apply_eq_comp,mul_apply_eq_comp,adj_pair (star v),
    adj_pair (star v),star_star,← adj_pair u,← mul_apply_eq_comp v,
    ← (commutant_iff.mp hb v hv).eq,mul_apply_eq_comp] at h
  exact h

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

def saDefect (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :=
  planeSum (saProject R x) - 1

theorem saDefect_star (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    star (saDefect R x) = saDefect R x := by
  rw [saDefect,star_sub,star_one,planeSum_star]

theorem saDefect_left (x : H) (ha : a ∈ R) :
    planeDiff (saProject R x) (a x) = (1-saDefect R x) (star a x) := by
  rw [planeDiff_left x ha,saDefect,sub_apply,sub_apply,one_apply_eq_self]
  abel

theorem saDefect_right (x : H) (hb : b ∈ commutantAlgebra R) :
    planeDiff (saProject R x) (b x) = (1+saDefect R x) (star b x) := by
  rw [planeDiff_right x hb,saDefect,add_sub_cancel]

theorem shifted_exchange (x : H)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (hs : star a = a) :
    let R := StarSubalgebra.centralizer ℂ S
    let L := planeDiff (saProject R x)
    let D := saDefect R x
    ∃ w ∈ R, L (b x) = w x ∧ L (w (a x)) = ((1-D)*a*(1+D)) (b x) := by
  intro R L D
  obtain ⟨w,hw,h,h'⟩ := exchange_opposite x hb
  refine ⟨w,hw,h,?_⟩
  have he : star w x = (1+D) (b x) := by
    rw [← h',saDefect_right x (show star b ∈ commutantAlgebra R from star_mem hb),star_star]
  change planeDiff (saProject R x) (w (a x)) = _
  rw [← mul_apply_eq_comp,saDefect_left x (R.mul_mem hw ha),star_mul,hs,mul_apply_eq_comp,he,
    mul_apply_eq_comp,mul_apply_eq_comp]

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

theorem weighted_exchange (c : ℂ)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) (ht : star b = b)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (hs : star a = a)
    (he : ∀ T ∈ StarSubalgebra.centralizer ℂ S, star T = T →
        ⟪T x,b x⟫_ℝ = ⟪T x,c • a x⟫_ℝ)
    {u v} (hu : u ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hv : v ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) :
    let R := StarSubalgebra.centralizer ℂ S
    let L := planeDiff (saProject R x)
    let D := saDefect R x
    let W := (1-D)*a*(1+D)
    2*⟪u x,L (b (L (v x)))⟫_ℂ = ⟪u x,(c • star W + star c • W) (v x)⟫_ℂ := by
  intro R L D W
  obtain ⟨p,hp,h₁,h₂⟩ := shifted_exchange x hu ha hs
  obtain ⟨q,hq,h₃,h₄⟩ := shifted_exchange x hv ha hs
  have swap (r s : H) : ⟪L r,s⟫_ℂ = ⟪L s,r⟫_ℂ := planeDiff_symm R x r s
  have swap' (r s : H) : ⟪r,L s⟫_ℂ = ⟪s,L r⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (swap s r)
  have h : 2*⟪u x,L (b (L (v x)))⟫_ℂ = 2*⟪q x,b (p x)⟫_ℂ := by
    rw [swap',adj_pair b,ht,h₁,h₃]
  have h₅ : ⟪q x,p (a x)⟫_ℂ = ⟪u x,star W (v x)⟫_ℂ := by
    rw [← h₃,swap,h₂,← adj_pair W]
  have h₆ : ⟪q (a x),p x⟫_ℂ = ⟪u x,W (v x)⟫_ℂ := by
    rw [← h₁,swap',h₄]
  rw [h,complex_swap_coeff c hb ht he hq hp,h₅,h₆,add_apply,smul_apply,smul_apply,
    inner_add_right,inner_smul_right,inner_smul_right]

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

def planeEquation (D a : H →L[ℂ] H) (t : ℝ) :=
  a-D*a*D+(Complex.I*t) • (D*a-a*D)

theorem planeEquation_expand {D : H →L[ℂ] H} (hD : star D = D)
    (hs : star a = a) (t : ℝ) :
    let c : ℂ := 1 + Complex.I*t
    let W := (1-D)*a*(1+D)
    c • star W + star c • W = (2:ℂ) • planeEquation D a t := by
  intro c W
  dsimp only [c,W,planeEquation]
  simp only [star_mul,star_add,star_sub,hs,hD,star_one,Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,sub_mul,mul_add,one_mul,mul_one,← mul_assoc]
  module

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

def OrbitDense (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Prop :=
  DenseRange (fun a : R => a.val x)

theorem OrbitDense.ext (hd : OrbitDense R x)
    (h : ∀ a ∈ R, ⟪a x,y⟫_ℂ = ⟪a x,(0:H)⟫_ℂ) : y = 0 := by
  apply ext_inner_left ℂ
  intro v
  exact DenseRange.induction_on hd (p := fun w => ⟪w,y⟫_ℂ = ⟪w,(0:H)⟫_ℂ) v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => h _ a.property)

theorem OrbitDense.ext_pair (hd : OrbitDense R x) {f g : H → H}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ a ∈ R, ∀ b ∈ R, ⟪a x,f (b x)⟫_ℂ = ⟪a x,g (b x)⟫_ℂ) (v : H) :
    f v = g v := by
  apply DenseRange.induction_on hd (p := fun w => f w = g w) v (isClosed_eq hf hg)
  intro b
  apply sub_eq_zero.mp
  apply hd.ext
  intro a ha
  rw [inner_sub_right,inner_zero_right,sub_eq_zero]
  exact he _ ha _ b.property

theorem solve_planeEquation
    (hd : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (ht : star b = b) (hn : ‖b‖ ≤ 1) (t : ℝ) :
    let R := StarSubalgebra.centralizer ℂ S
    let L := planeDiff (saProject R x)
    ∃ a ∈ R, star a = a ∧ ‖a‖ ≤ 1 ∧
      ∀ v, L (b (L v)) = planeEquation (saDefect R x) a t v := by
  intro R L
  let c := 1+Complex.I*t
  obtain ⟨a,ha,hs,h₀,he⟩ := solve_real_compression c (by simp [c]) x hb hn
  refine ⟨a,ha,hs,h₀,hd.ext_pair (f := fun v => L (b (L v))) (by fun_prop)
    (planeEquation _ _ _).continuous ?_⟩
  intro u hu v hv
  have h := weighted_exchange c hb ht ha hs he hu hv
  dsimp only at h
  unfold c at h
  rw [planeEquation_expand (saDefect_star _ _) hs t,smul_apply,inner_smul_right] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h

end PureSW
end