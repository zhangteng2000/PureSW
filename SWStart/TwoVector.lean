import SWStart.Partition
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The two-vector case of the bicommutant theorem. The orthogonal projection onto a cyclic subspace
    in the direct sum of two copies of the Hilbert space turns commutation into simultaneous approximation. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Two (H : Type*) [NormedAddCommGroup H] := WithLp 2 (H × H)
def pairVec (v w : H) : Two H := WithLp.toLp 2 (v,w)

def doubleOp (t : H →L[ℂ] H) : Two H →L[ℂ] Two H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((t.comp (WithLp.fstL 2 ℂ H H)).prod (t.comp (WithLp.sndL 2 ℂ H H)))

omit [CompleteSpace H] in
theorem double_apply (t : H →L[ℂ] H) (x y : H) :
    doubleOp t (pairVec x y) = pairVec (t x) (t y) := rfl

theorem double_inner (t : H →L[ℂ] H) (x y : Two H) :
    ⟪doubleOp (star t) x,y⟫_ℂ = ⟪x,doubleOp t y⟫_ℂ := by
  change ⟪t.adjoint x.fst,y.fst⟫_ℂ + ⟪t.adjoint x.snd,y.snd⟫_ℂ =
    ⟪x.fst,t y.fst⟫_ℂ + ⟪x.snd,t y.snd⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

def DoubleCommutes (C : StarSubalgebra ℂ (H →L[ℂ] H)) (Z : H →L[ℂ] H) : Prop :=
  ∀ t : H →L[ℂ] H, (∀ a ∈ C, Commute t a) → Commute t Z

variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {Z : H →L[ℂ] H}

theorem double_commute (hz : DoubleCommutes C Z) {t : Two H →L[ℂ] Two H}
    (ht : ∀ a ∈ C, Commute t (doubleOp a)) : Commute t (doubleOp Z) := by
  let U := (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap
  let l : H →L[ℂ] Two H := U.comp ((ContinuousLinearMap.id ℂ H).prod 0)
  let r : H →L[ℂ] Two H := U.comp ((0 : H →L[ℂ] H).prod (ContinuousLinearMap.id ℂ H))
  have he (i : H →L[ℂ] Two H) (hi : ∀ a : H →L[ℂ] H, ∀ x, doubleOp a (i x) = i (a x))
      (j : Two H →L[ℂ] H) (hj : ∀ a : H →L[ℂ] H, ∀ x, j (doubleOp a x) = a (j x)) (x : H) :
      j (t (i (Z x))) = Z (j (t (i x))) := by
    refine DFunLike.congr_fun (hz (j.comp (t.comp i)) ?_) x
    intro a ha
    apply ContinuousLinearMap.ext
    intro y
    change j (t (i (a y))) = a (j (t (i y)))
    rw [← hi,← hj]
    exact congrArg j (DFunLike.congr_fun (ht a ha).eq (i y))
  have col (i : H →L[ℂ] Two H) (hi : ∀ a : H →L[ℂ] H, ∀ x, doubleOp a (i x) = i (a x))
      (x : H) : t (doubleOp Z (i x)) = doubleOp Z (t (i x)) := by
    rw [hi]
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ H H).injective
    exact Prod.ext (he i hi (WithLp.fstL 2 ℂ H H) (fun _ _ => rfl) x)
      (he i hi (WithLp.sndL 2 ℂ H H) (fun _ _ => rfl) x)
  have hl (a : H →L[ℂ] H) (x) : doubleOp a (l x) = l (a x) := by
    change pairVec (a x) (a 0) = pairVec (a x) 0
    rw [map_zero]
  have hr (a : H →L[ℂ] H) (x) : doubleOp a (r x) = r (a x) := by
    change pairVec (a 0) (a x) = pairVec 0 (a x)
    rw [map_zero]
  apply ContinuousLinearMap.ext
  intro x
  have hx : l x.fst + r x.snd = x := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ H H).injective
    exact Prod.ext (add_zero _) (zero_add _)
  change t (doubleOp Z x) = doubleOp Z (t x)
  have hh : t (doubleOp Z (l x.fst + r x.snd)) = doubleOp Z (t (l x.fst + r x.snd)) := by
    rw [map_add,map_add,map_add,map_add,col l hl,col r hr]
  rwa [hx] at hh

def twoOrbit (C : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Two H) : Submodule ℂ (Two H) where
  carrier := {x | ∃ a ∈ C, doubleOp a v = x}
  zero_mem' := ⟨0,C.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,C.add_mem ha hb,rfl⟩
  smul_mem' := by
    rintro z _ ⟨a,ha,rfl⟩
    exact ⟨_,C.toSubalgebra.toSubmodule.smul_mem z ha,rfl⟩

theorem in_twoOrbit_closure (hz : DoubleCommutes C Z) (v : Two H) :
    doubleOp Z v ∈ (twoOrbit C v).topologicalClosure := by
  let T := twoOrbit C v
  let K := T.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure T).completeSpace_coe
  have hk (a : H →L[ℂ] H) (ha : a ∈ C) : MapsTo (doubleOp a) (K : Set (Two H)) K := by
    have hm : MapsTo (doubleOp a) (T : Set (Two H)) T := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨_,C.mul_mem ha hb,rfl⟩
    exact hm.closure (doubleOp a).continuous
  have hv : v ∈ K := T.le_topologicalClosure ⟨1,C.one_mem,rfl⟩
  have hc (a : H →L[ℂ] H) (ha : a ∈ C) : Commute K.starProjection (doubleOp a) := by
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (doubleOp a x) = doubleOp a (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hk a ha (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← double_inner]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hk _ (star_mem ha) hy)
  apply Submodule.starProjection_eq_self_iff.mp
  exact (DFunLike.congr_fun (double_commute hz hc).eq v).trans
    (congrArg (doubleOp Z) (Submodule.starProjection_eq_self_iff.mpr hv))

end PureSW
end