import SWStart.TwoVector

/-! Simultaneous approximation of an operator and its adjoint on two prescribed vectors. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {Z : H →L[ℂ] H}

theorem mixed_closure (hz : DoubleCommutes C Z) (x y : H) :
    pairVec (star Z x) (Z y) ∈
      closure {w | ∃ a ∈ C, pairVec (star a x) (a y) = w} := by
  let _ : InnerProductSpace ℝ (Two H) := InnerProductSpace.rclikeToReal ℂ _
  let M : Submodule ℝ (Two H) :=
    { carrier := {w | ∃ a ∈ C, pairVec (star a x) (a y) = w}
      zero_mem' := ⟨0,C.zero_mem,by rw [star_zero]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨_,C.add_mem ha hb,by rw [star_add]; rfl⟩
      smul_mem' := by
        rintro z _ ⟨a,ha,rfl⟩
        refine ⟨_,C.toSubalgebra.toSubmodule.smul_mem (z:ℂ) ha,?_⟩
        rw [star_smul,Complex.star_def,Complex.conj_ofReal]
        rfl }
  change pairVec (star Z x) (Z y) ∈ M.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  let f (w : Two H) := (⟪pairVec x v.snd,w⟫_ℂ).re
  have hfe (a : H →L[ℂ] H) :
      ⟪pairVec (star a x) (a y),v⟫_ℝ = f (doubleOp a (pairVec v.fst y)) := by
    change (⟪a.adjoint x,v.fst⟫_ℂ + ⟪a y,v.snd⟫_ℂ).re =
      (⟪x,a v.fst⟫_ℂ + ⟪v.snd,a y⟫_ℂ).re
    rw [ContinuousLinearMap.adjoint_inner_left,Complex.add_re,Complex.add_re]
    exact congrArg (fun z : ℝ => (⟪x,a v.fst⟫_ℂ).re + z)
      (inner_re_symm (𝕜 := ℂ) _ _)
  rw [hfe]
  have hf : Continuous f := Complex.continuous_re.comp (continuous_const.inner continuous_id)
  apply closure_minimal (s := (twoOrbit C (pairVec v.fst y) : Set (Two H))) _
    (isClosed_eq hf continuous_const) (in_twoOrbit_closure hz _)
  rintro _ ⟨a,ha,rfl⟩
  exact (hfe a).symm.trans ((Submodule.mem_orthogonal M _).mp hv _ ⟨a,ha,rfl⟩)

theorem mixed_approx (hz : DoubleCommutes C Z) (x y : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ∈ C, ‖star a x - star Z x‖^2 + ‖a y - Z y‖^2 < δ := by
  obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (mixed_closure hz x y)
    (Real.sqrt δ) (Real.sqrt_pos_of_pos hδ)
  rw [dist_comm,dist_eq_norm] at hd
  have hh := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hδ.le,WithLp.prod_norm_sq_eq_of_L2] at hh
  exact ⟨a,ha,hh⟩

end PureSW
end