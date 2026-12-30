import SWStart.States
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Linarith

/-! Weak operator compactness of the unit ball. Use the product of the matrix coefficient spaces
    to model the topology, then recover bounded operators by the Riesz representation theorem. -/
noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def matrixValues (T : H →L[ℂ] H) (p : H × H) : ℂ := ⟪T p.1,p.2⟫_ℂ

def weakBall (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set (H × H → ℂ) :=
  closure (matrixValues '' (closedBall (0 : H →L[ℂ] H) 1))

theorem weakBall_bound {f : H × H → ℂ} (hf : f ∈ weakBall H) (x y : H) :
    ‖f (x,y)‖ ≤ ‖x‖ * ‖y‖ := by
  let V := {k : H × H → ℂ | ‖k (x,y)‖ ≤ ‖x‖ * ‖y‖}
  have hV : IsClosed V := isClosed_le (continuous_apply (x,y)).norm continuous_const
  apply closure_minimal _ hV hf
  rintro _ ⟨T,hT,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hT
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hT)) (norm_nonneg _))

theorem weakBall_compact : IsCompact (weakBall H) := by
  apply (isCompact_univ_pi (fun p : H × H =>
    isCompact_closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖))).of_isClosed_subset isClosed_closure
  intro f hf p _
  rw [mem_closedBall,dist_zero_right]
  exact weakBall_bound hf _ _

theorem weakBall_eq {f : H × H → ℂ} (hf : f ∈ weakBall H)
    (g h : (H × H → ℂ) → ℂ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ T : H →L[ℂ] H, g (matrixValues T) = h (matrixValues T)) : g f = h f := by
  apply closure_minimal _ (isClosed_eq hg hh) hf
  rintro _ ⟨T,_,rfl⟩
  exact he T

variable [CompleteSpace H]

theorem weakBall_realize {f : H × H → ℂ} (hf : f ∈ weakBall H) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ matrixValues T = f := by
  have hlin (x : H) : ∃ z : H, ∀ y : H, ⟪z,y⟫_ℂ = f (x,y) := by
    let t : H →ₗ[ℂ] ℂ :=
      { toFun := fun y => f (x,y)
        map_add' := by
          intro y z
          apply weakBall_eq hf (fun k => k (x,y+z)) (fun k => k (x,y)+k (x,z))
            (continuous_apply _) ((continuous_apply _).add (continuous_apply _))
          intro T
          exact inner_add_right _ _ _
        map_smul' := by
          intro r y
          apply weakBall_eq hf (fun k => k (x,r • y)) (fun k => r * k (x,y))
            (continuous_apply _) (continuous_const.mul (continuous_apply _))
          intro T
          exact inner_smul_right _ _ _ }
    let l := t.mkContinuous ‖x‖ (weakBall_bound hf x)
    refine ⟨(InnerProductSpace.toDual ℂ H).symm l,fun y => ?_⟩
    exact DFunLike.congr_fun ((InnerProductSpace.toDual ℂ H).apply_symm_apply l) y
  choose z hz using hlin
  let L : H →ₗ[ℂ] H :=
    { toFun := z
      map_add' := by
        intro x y
        apply ext_inner_right ℂ
        intro w
        rw [inner_add_left,hz,hz,hz]
        apply weakBall_eq hf (fun k => k (x+y,w)) (fun k => k (x,w)+k (y,w))
          (continuous_apply _) ((continuous_apply _).add (continuous_apply _))
        intro T
        simp only [matrixValues,map_add,inner_add_left]
      map_smul' := by
        intro r x
        apply ext_inner_right ℂ
        intro w
        rw [inner_smul_left,hz,hz]
        apply weakBall_eq hf (fun k => k (r • x,w)) (fun k => star r * k (x,w))
          (continuous_apply _) (continuous_const.mul (continuous_apply _))
        intro T
        simp only [matrixValues,map_smul,inner_smul_left,Complex.star_def] }
  have hb (x : H) : ‖L x‖ ≤ 1 * ‖x‖ := by
    have he := weakBall_bound hf x (z x)
    rw [← hz,inner_self_eq_norm_sq_to_K] at he
    change ‖(‖z x‖ : ℂ)^2‖ ≤ _ at he
    rw [norm_pow,Complex.norm_of_nonneg (norm_nonneg _)] at he
    change ‖z x‖ ≤ 1 * ‖x‖
    nlinarith [norm_nonneg x,norm_nonneg (z x)]
  exact ⟨L.mkContinuous 1 hb,ContinuousLinearMap.opNorm_le_bound _ zero_le_one hb,
    funext fun p => hz p.1 p.2⟩

end PureSW
end