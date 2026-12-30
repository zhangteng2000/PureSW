import SWStart.KrausGrid

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
theorem krOrbit_grid (d : StandardModular R x)
    (hy : OrbitDense R y) (hy' : OrbitDense (commutantAlgebra R) y) :
    OrbitDense (krMatrix R) (krDiag x y) ∧
      OrbitDense (commutantAlgebra (krMatrix R)) (krDiag x y) := by
  have h (i : Bool) : OrbitDense R (if i then y else x) := by
    cases i
    · exact d.dense
    · exact hy
  have h' (i : Bool) : OrbitDense (commutantAlgebra R) (if i then y else x) := by
    cases i
    · exact d.codense
    · exact hy'
  constructor
  · apply krOrbit_cells
    intro i j
    exact krOrbit_embed (h j) (krCell (i,j))
      (fun a ha => ⟨_,krLeft_mem i j ha,krLeft_diag i j a x y⟩)
  · apply krOrbit_cells
    intro i j
    exact krOrbit_embed (h' i) (krCell (i,j))
      (fun a ha => ⟨_,krRight_mem j i ha,krRight_diag j i a x y⟩)

theorem kr_cell_conj (d : StandardModular R x)
    (D : StandardModular (krMatrix R) (krDiag x y)) (v : H) :
    D.j.J (krCell (false,false) v) = krCell (false,false) (d.j.J v) :=
  kr_restrict_conj d D _ (by intro w;rw [krCell_adj,krView_self])
    (krSaLift_cell R x y) (krSaLift_adj d y) v

theorem krRight_mul_one (i j k : Bool) :
    krRight i k (1 : H →L[ℂ] H) * krRight k j 1=krRight i j 1 := by
  apply krGrid_op_ext
  intro u v z
  by_cases h : j=v <;>
    simp [mul_apply_eq_comp,krRight_cell,h,one_apply_eq_self]

theorem kr_mirror_proj (d : StandardModular R x)
    (D : StandardModular (krMatrix R) (krDiag x y)) (i : Bool) :
    D.j.mirror (krRight i i 1)=krLeft i i 1 := by
  apply kr_mirror_eq D (krRight_mem i i (one_mem _)) (krLeft_mem i i (one_mem _))
  rw [krRight_diag,krLeft_diag,one_apply_eq_self]
  cases i
  · exact (kr_cell_conj d D x).trans (congrArg _ d.fixed)
  · have hh := D.fixed
    change D.j.J (krCell (false,false) x+krCell (true,true) y) =
      krCell (false,false) x+krCell (true,true) y at hh
    rw [map_add,kr_cell_conj d D,d.fixed] at hh
    exact add_left_cancel hh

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
theorem kr_transfer (d : StandardModular R x)
    (D : StandardModular (krMatrix R) (krDiag x y)) :
    ∃ U ∈ krMatrix R, star U*U=krLeft true true 1 ∧ krLeft false false 1*U=U ∧
      D.j.J (U (krCell (true,false) y))=U (krCell (true,false) y) := by
  let S := krRight false true (1 : H →L[ℂ] H)
  let U := D.j.mirror S
  have hs : S ∈ commutantAlgebra (krMatrix R) := krRight_mem _ _ (one_mem _)
  have hu : U ∈ krMatrix R := D.mirror_right S hs
  have he : star S*S=krRight true true 1 := by
    unfold S
    rw [krRight_star,star_one,krRight_mul_one]
  have he' : krRight false false 1*S=S := krRight_mul_one false true false
  have hc := commutant_iff.mp hs U hu
  refine ⟨U,hu,?_,?_,?_⟩
  · unfold U
    rw [D.j.star_mirror,← D.j.mul,he,kr_mirror_proj d D]
  · unfold U
    rw [← kr_mirror_proj d D,← D.j.mul,he']
  · have hh : S (krDiag x y)=krCell (true,false) y := by
      rw [show S=krRight false true 1 from rfl,krRight_diag,one_apply_eq_self]
      rfl
    rw [← hh]
    calc D.j.J (U (S (krDiag x y))) = S (U (krDiag x y)) := by
           unfold U
           rw [D.j.apply,D.j.apply,D.fixed,D.j.invol]
         _ = _ := DFunLike.congr_fun hc.eq _

theorem kr_entry_support {U : KrGrid H →L[ℂ] KrGrid H}
    (hu : U ∈ krMatrix R) (h : krLeft false false 1*U=U) (v : H) :
    krCell (false,false) (krEntry false true U v)=U (krCell (true,false) v) := by
  let Q := krRight false false (1 : H →L[ℂ] H)
  have hc : Commute Q U := commutant_iff.mp (krRight_mem _ _ (one_mem _)) _ hu
  have he : Q (krCell (true,false) v)=krCell (true,false) v := by
    simp [Q,krRight_cell]
  rw [krEntry_apply,← krLeft_right]
  change krLeft false false 1 (Q (U (krCell (true,false) v)))=_
  rw [← mul_apply_eq_comp Q,hc.eq,mul_apply_eq_comp,he,← mul_apply_eq_comp,h]

theorem kr_entry_iso {U : KrGrid H →L[ℂ] KrGrid H}
    (hu : U ∈ krMatrix R) (h : krLeft false false 1*U=U)
    (he : star U*U=krLeft true true 1) :
    star (krEntry false true U)*krEntry false true U=1 := by
  have hk (i : Bool) (v w : H) :
      ⟪krCell (i,false) v,krCell (i,false) w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rw [kr_inner,krView_self]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [mul_apply_eq_comp,← adj_pair,← hk false,kr_entry_support hu h,kr_entry_support hu h,
    adj_pair U,← mul_apply_eq_comp,he,krLeft_cell,ite_eq_left rfl,one_apply_eq_self,hk]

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
universe u

/-- For invertible T, a 2 × 2 matrix action gives r with the same right modulus as T and with r z fixed by modular conjugation. -/
theorem kraus_modular_root
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      AzRecovery K)
    {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G} (d : StandardModular B z)
    (T : G →L[ℂ] G) (hT : T ∈ B) (hu : IsUnit T) :
    ∃ r ∈ B, star r*r=star T*T ∧ d.j.J (r z)=r z := by
  obtain ⟨ht,ht'⟩ := krOrbit_target d hT hu
  obtain ⟨hl,hr⟩ := krOrbit_grid d ht ht'
  obtain ⟨D⟩ := standard_modular_of_recovery (h (KrGrid G)) (S := krOpp B) hl hr
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := kr_transfer d D
  let V := krEntry false true U
  have hv : V ∈ B := krEntry_mem d false true hU
  have he : star V*V=1 := kr_entry_iso hU h₂ h₁
  refine ⟨V*T,mul_mem hv hT,?_,?_⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star V),he,one_mul]
  · have ha := kr_entry_support hU h₂ (T z)
    have hb := kr_cell_conj d D (V (T z))
    change krCell (false,false) (V (T z))=U (krCell (true,false) (T z)) at ha
    rw [ha,h₃,← ha] at hb
    have hc := congrArg (krView (false,false)) hb.symm
    rw [krView_self,krView_self] at hc
    exact hc

end PureSW
end
