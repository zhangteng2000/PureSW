import SWStart.KrausPlane

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
abbrev KrGrid (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : Bool × Bool => H)

def krView (i : Bool × Bool) : KrGrid H →L[ℂ] H :=
  PiLp.proj 2 (fun _ => H) i

def krCell (i : Bool × Bool) : H →L[ℂ] KrGrid H := (krView i).adjoint

theorem kr_inner (i : Bool × Bool) (u : H) (w : KrGrid H) :
    ⟪krCell i u,w⟫_ℂ=⟪u,krView i w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem krCell_single (i : Bool × Bool) (u : H) :
    krCell i u = PiLp.single 2 i u := by
  apply ext_inner_right ℂ
  intro w
  rw [kr_inner,PiLp.inner_apply]
  simp only [PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [krView]
  · intro j _ hj
    simp [hj]
  · simp

theorem krView_cell (i j : Bool × Bool) (u : H) :
    krView i (krCell j u)=if i=j then u else 0 := by
  rw [krCell_single]
  exact PiLp.single_apply 2 H j u i

theorem krView_self (i : Bool × Bool) (u : H) : krView i (krCell i u)=u := by
  simp [krView_cell]

theorem krCell_adj (i : Bool × Bool) : (krCell i : H →L[ℂ] KrGrid H).adjoint=krView i :=
  ContinuousLinearMap.adjoint_adjoint _

theorem krGrid_ext {v w : KrGrid H}
    (h : ∀ i j : Bool, krView (i,j) v=krView (i,j) w) : v=w := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  exact h i j

theorem krGrid_expand (w : KrGrid H) :
    w=krCell (false,false) (krView (false,false) w)+krCell (false,true) (krView (false,true) w)
    +krCell (true,false) (krView (true,false) w)+krCell (true,true) (krView (true,true) w) := by
  apply krGrid_ext
  intro i j
  cases i <;> cases j <;> simp [map_add,krView_cell]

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
def krMove (i j : Bool × Bool) (a : H →L[ℂ] H) : KrGrid H →L[ℂ] KrGrid H :=
  (krCell i).comp (a.comp (krView j))

def krLeft (i j : Bool) (a : H →L[ℂ] H) : KrGrid H →L[ℂ] KrGrid H :=
  krMove (i,false) (j,false) a + krMove (i,true) (j,true) a

def krRight (i j : Bool) (a : H →L[ℂ] H) : KrGrid H →L[ℂ] KrGrid H :=
  krMove (false,i) (false,j) a + krMove (true,i) (true,j) a

theorem krMove_star (i j : Bool × Bool) (a : H →L[ℂ] H) :
    star (krMove i j a)=krMove j i (star a) := by
  rw [krMove,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,krCell_adj]
  rfl

theorem krStar_pair {a b c d : H →L[ℂ] H} (ha : star a=c) (hb : star b=d) :
    star (a+b)=c+d := by rw [star_add,ha,hb]

theorem krLeft_star (i j : Bool) (a : H →L[ℂ] H) :
    star (krLeft i j a)=krLeft j i (star a) := by
  exact krStar_pair (krMove_star _ _ _) (krMove_star _ _ _)

theorem krRight_star (i j : Bool) (a : H →L[ℂ] H) :
    star (krRight i j a)=krRight j i (star a) := by
  exact krStar_pair (krMove_star _ _ _) (krMove_star _ _ _)

theorem krMove_apply (i j : Bool × Bool) (a : H →L[ℂ] H) (w : KrGrid H) :
    krMove i j a w=krCell i (a (krView j w)) := rfl

theorem krLeft_cell (i j : Bool) (a : H →L[ℂ] H) (k l : Bool) (v : H) :
    krLeft i j a (krCell (k,l) v) = if j=k then krCell (i,l) (a v) else 0 := by
  cases l <;> by_cases h : j=k <;>
    simp [krLeft,krMove_apply,krView_cell,h]

theorem krRight_cell (i j : Bool) (a : H →L[ℂ] H) (k l : Bool) (v : H) :
    krRight i j a (krCell (k,l) v) = if j=l then krCell (k,i) (a v) else 0 := by
  cases k <;> by_cases h : j=l <;>
    simp [krRight,krMove_apply,krView_cell,h]

theorem krGrid_op_ext {T U : KrGrid H →L[ℂ] KrGrid H}
    (h : ∀ i j : Bool, ∀ v : H, T (krCell (i,j) v)=U (krCell (i,j) v)) : T=U := by
  apply ContinuousLinearMap.ext
  intro w
  rw [krGrid_expand w]
  simp only [map_add,h]

theorem kr_commute {a b : H →L[ℂ] H} (h : Commute b a) (i j k l : Bool) :
    Commute (krRight i j b) (krLeft k l a) := by
  apply krGrid_op_ext
  intro s t v
  have he : b (a v)=a (b v) := DFunLike.congr_fun h.eq v
  by_cases hs : l=s <;> by_cases ht : j=t <;>
    simp [mul_apply_eq_comp,krLeft_cell,krRight_cell,hs,ht,he]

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
def krOpp (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (KrGrid H →L[ℂ] KrGrid H) :=
  {U | ∀ i j : Bool, ∀ a ∈ R,
    Commute U (krLeft i j a) ∧ Commute (star U) (krLeft i j a)}

def krMatrix (R : StarSubalgebra ℂ (H →L[ℂ] H)) : StarSubalgebra ℂ (KrGrid H →L[ℂ] KrGrid H) :=
  StarSubalgebra.centralizer ℂ (krOpp R)

theorem krLeft_mem (i j : Bool) (ha : a ∈ R) : krLeft i j a ∈ krMatrix R :=
  (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    (fun U hU => ⟨(hU i j a ha).1.eq,(hU i j a ha).2.eq⟩)

theorem krRight_mem (i j : Bool) (hb : b ∈ commutantAlgebra R) :
    krRight i j b ∈ commutantAlgebra (krMatrix R) := by
  have h : krRight i j b ∈ krOpp R := by
    intro k l a ha
    rw [krRight_star]
    exact ⟨kr_commute (commutant_iff.mp hb _ ha) i j k l,
      kr_commute (commutant_iff.mp (show star b ∈ commutantAlgebra R from star_mem hb) _ ha) j i k l⟩
  apply commutant_iff.mpr
  intro A hA
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hA _ h).1

def krDiag (x y : H) : KrGrid H := krCell (false,false) x + krCell (true,true) y

theorem krLeft_diag (i j : Bool) (a : H →L[ℂ] H) (x y : H) :
    krLeft i j a (krDiag x y) = krCell (i,j) (a (if j then y else x)) := by
  cases j <;> simp [krDiag,krLeft_cell]

theorem krRight_diag (i j : Bool) (b : H →L[ℂ] H) (x y : H) :
    krRight i j b (krDiag x y) = krCell (j,i) (b (if j then y else x)) := by
  cases j <;> simp [krDiag,krRight_cell]

theorem krRight_view (i j k : Bool) (a : H →L[ℂ] H) (w : KrGrid H) :
    krView (k,i) (krRight i j a w) = a (krView (k,j) w) := by
  cases k <;> simp [krRight,krMove_apply,krView_cell]

theorem krLeft_right (i j : Bool) (w : KrGrid H) :
    krLeft i i 1 (krRight j j 1 w)=krCell (i,j) (krView (i,j) w) := by
  unfold krRight
  rw [add_apply,krMove_apply,krMove_apply,one_apply_eq_self,one_apply_eq_self,
    map_add,krLeft_cell,krLeft_cell]
  cases i <;> simp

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
theorem kr_mem_of_commute (d : StandardModular R x)
    (h : ∀ b ∈ commutantAlgebra R, Commute a b) : a ∈ R := by
  have hc : d.j.mirror a ∈ commutantAlgebra R := by
    apply commutant_iff.mpr
    intro c hc
    have hh := congrArg d.j.mirror (h _ (d.mirror_left _ hc)).eq
    rw [d.j.mul,d.j.mul,d.j.twice] at hh
    exact hh
  exact d.j.twice a ▸ d.mirror_right _ hc

def krRange (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H where
  carrier := range (fun a : R => a.val x)
  zero_mem' := ⟨⟨0,zero_mem R⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,rfl⟩
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    exact ⟨c • a,rfl⟩

theorem krOrbit_cells {N : StarSubalgebra ℂ (KrGrid H →L[ℂ] KrGrid H)}
    {w : KrGrid H} (h : ∀ i j : Bool, ∀ v, krCell (i,j) v ∈ (krRange N w).topologicalClosure) :
    OrbitDense N w := by
  intro u
  change u ∈ (krRange N w).topologicalClosure
  rw [krGrid_expand u]
  exact add_mem (add_mem (add_mem (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _)

theorem krOrbit_embed {N : StarSubalgebra ℂ (K →L[ℂ] K)}
    (h : OrbitDense R x) (E : H →L[ℂ] K)
    (hl : ∀ a ∈ R, ∃ A ∈ N, A X=E (a x)) (v : H) :
    E v ∈ (krRange N X).topologicalClosure := by
  apply DenseRange.induction_on h (p := fun z => E z ∈ (krRange N X).topologicalClosure)
    v ((krRange N X).isClosed_topologicalClosure.preimage E.continuous)
  intro a
  obtain ⟨A,hA,hA'⟩ := hl a.val a.property
  exact (krRange N X).le_topologicalClosure ⟨⟨A,hA⟩,hA'⟩

theorem krOrbit_target (d : StandardModular R x) (ha : a ∈ R) (hu : IsUnit a) :
    OrbitDense R (a x) ∧ OrbitDense (commutantAlgebra R) (a x) := by
  obtain ⟨u,rfl⟩ := hu
  let b := (↑(u⁻¹) : H →L[ℂ] H)
  have h₁ : b*u=1 := u.inv_mul
  have h₂ : (u : H →L[ℂ] H)*b=1 := u.mul_inv
  have hb : b ∈ R := by
    apply kr_mem_of_commute d
    intro c hc
    have he := (commutant_iff.mp hc _ ha).eq
    calc b*c = b*c*(u*b) := by rw [h₂,mul_one]
         _ = c*b := by rw [← mul_assoc,mul_assoc b c,he,← mul_assoc,h₁,one_mul]
  constructor
  · intro z
    apply closure_mono _ (d.dense z)
    rintro _ ⟨c,rfl⟩
    refine ⟨⟨_,R.mul_mem c.property hb⟩,?_⟩
    change (c.val*b) (u.val x)=c.val x
    rw [← mul_apply_eq_comp,mul_assoc,h₁,mul_one]
  · intro z
    have he (v) : u.val v ∈ (krRange (commutantAlgebra R) (u.val x)).topologicalClosure := by
      refine krOrbit_embed d.codense u.val ?_ v
      intro c hc
      exact ⟨c,hc,DFunLike.congr_fun (commutant_iff.mp hc _ ha).eq x⟩
    have ht := he (b z)
    rw [← mul_apply_eq_comp,h₂,one_apply_eq_self] at ht
    exact ht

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
def krEntry (i j : Bool) (U : KrGrid H →L[ℂ] KrGrid H) : H →L[ℂ] H :=
  (krView (i,false)).comp (U.comp (krCell (j,false)))

theorem krEntry_apply (i j : Bool) (U : KrGrid H →L[ℂ] KrGrid H) (v : H) :
    krEntry i j U v = krView (i,false) (U (krCell (j,false) v)) := rfl

theorem krEntry_mem (d : StandardModular R x) (i j : Bool)
    {U : KrGrid H →L[ℂ] KrGrid H} (h : U ∈ krMatrix R) : krEntry i j U ∈ R := by
  apply kr_mem_of_commute d
  intro b hb
  let Q := krRight false false b
  have hc : Commute Q U := commutant_iff.mp (krRight_mem false false hb) _ h
  apply ContinuousLinearMap.ext
  intro v
  have he : Q (krCell (j,false) v)=krCell (j,false) (b v) := by
    simp [Q,krRight_cell]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,krEntry_apply,krEntry_apply,← he,
    ← mul_apply_eq_comp,hc.eq.symm,mul_apply_eq_comp]
  exact krRight_view _ _ _ _ _

theorem krEntry_star (i j : Bool) (U : KrGrid H →L[ℂ] KrGrid H) :
    star (krEntry i j U) = krEntry j i (star U) := by
  rw [krEntry,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp,krCell_adj]
  rfl

theorem krSaLift_cell (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x y : H) :
    KrSaLift R x (krMatrix R) (krDiag x y) (krCell (false,false)) := by
  intro a ha hs
  exact ⟨_,krLeft_mem false false ha,by rw [krLeft_star,hs],krLeft_diag false false a x y⟩

theorem krSaLift_adj (d : StandardModular R x) (y : H) :
    KrSaLift (krMatrix R) (krDiag x y) R x (krCell (false,false)).adjoint := by
  intro U hU hs
  refine ⟨_,krEntry_mem d false false hU,by rw [krEntry_star,hs],?_⟩
  let Q := krRight false false (1 : H →L[ℂ] H)
  have hc : Commute Q U :=
    commutant_iff.mp (krRight_mem false false (one_mem _)) _ hU
  have he : Q (krDiag x y)=krCell (false,false) x := by simp [Q,krRight_diag]
  rw [krCell_adj,krEntry_apply,← he,← mul_apply_eq_comp,hc.eq.symm,mul_apply_eq_comp]
  exact krRight_view _ _ _ _ _

end PureSW
end
