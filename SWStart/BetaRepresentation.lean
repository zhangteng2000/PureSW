import SWStart.BetaIsometry
import SWStart.BetaContinuity

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable (h : BetaSource d e)

def BetaSource.rep (h : BetaSource d e) (t : ℝ) : 𝓑 →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun a := h.act t a.val
  map_zero' := h.central_fix t (𝓑).zero_mem (fun _ _ => Commute.zero_left _)
  map_one' := h.central_fix t (𝓑).one_mem (fun _ _ => Commute.one_left _)
  map_add' a b := h.map_add t a.property b.property
  map_mul' a b := h.map_mul t a.property b.property
  commutes' := by
    intro c
    change h.act t (algebraMap ℂ (H →L[ℂ] H) c) = _
    exact h.central_fix t ((𝓑).algebraMap_mem c) fun b _ => Algebra.commutes _ _
  map_star' a := h.map_star t a.property

theorem beta_rep_bound [IsClosed (B : Set (H →L[ℂ] H))]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ha : a ∈ B) : ‖π ⟨a,ha⟩‖ ≤ ‖a‖ := by
  have hb := NonUnitalStarAlgHom.norm_apply_le π (⟨a,ha⟩ : B)
  exact hb

theorem BetaSource.norm_le (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    ‖h.act t a‖ ≤ ‖a‖ := by
  let _ : IsClosed (𝓑 : Set (H →L[ℂ] H)) := by
    rw [stableAlgebra_centralizer S x]
    exact Set.isClosed_centralizer _
  exact beta_rep_bound (h.rep t) ha

theorem BetaSource.norm_act (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    ‖h.act t a‖ = ‖a‖ := by
  have hh := h.norm_le (-t) (h.mem t ha)
  rw [h.cancel _ ha] at hh
  exact le_antisymm (h.norm_le _ ha) hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable (h : BetaSource d e)

theorem BetaSource.cont_act (h : BetaSource d e) (ha : a ∈ 𝓑) (y : H) :
    Continuous (fun t => h.act t a y) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T (t : ℝ) := h.act t a - h.act p a
  have hc : Tendsto (fun t => T t x) (𝓝 p) (𝓝 0) := by
    have ht := ((h.cont_unit ha).tendsto p).sub_const (h.act p a x)
    rw [sub_self] at ht
    simpa only [T,sub_apply] using ht
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun t => T t y) (𝓝 p) (𝓝 0)
  apply DenseRange.induction_on d.codense (p := fun z => Tendsto (fun t => T t z)
    (𝓝 p) (𝓝 0)) y
  · apply strong_zero_closed (C := ‖a‖+‖a‖+1) (by positivity)
    filter_upwards with t
    intro z
    apply ((T t).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [h.norm_act _ ha,h.norm_act _ ha]
    exact le_add_of_nonneg_right zero_le_one
  intro c
  have ht := (c.val.continuous.tendsto 0).comp hc
  rw [map_zero] at ht
  apply ht.congr'
  filter_upwards with t
  have hm : T t ∈ 𝓜 := (𝓜).sub_mem (h.mem t ha).1 (h.mem p ha).1
  exact DFunLike.congr_fun (commutant_iff.mp c.property _ hm).eq x

end PureSW
end
