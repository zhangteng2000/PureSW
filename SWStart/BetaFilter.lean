import SWStart.BetaModular
import SWStart.BetaInner
import SWStart.BetaRepresentation
import SWStart.FreqWindow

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

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

def BetaSource.family (h : BetaSource d e) (ha : a ∈ 𝓑) : AzFamily H where
  T t := h.act t a
  cont := h.cont_act ha
  bound := ‖a‖
  nonneg := norm_nonneg _
  norm t y := ((h.act t a).le_opNorm y).trans_eq (by rw [h.norm_act _ ha])

def BetaSource.filter (h : BetaSource d e) (k : AzTransfer) (ha : a ∈ 𝓑) :=
  azAvg k (h.family ha)

theorem BetaSource.filter_apply (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (y : H) :
    h.filter k ha y = ∫ t, k.w t • h.act t a y := rfl

theorem BetaSource.filter_int (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (y : H) :
    Integrable (fun t => k.w t • h.act t a y) := azAvgInt _ (h.family ha) y

theorem BetaSource.filter_mem (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) : h.filter k ha ∈ 𝓑 := by
  apply d.freq_system.closed
  intro b hb
  show b*h.filter k ha = h.filter k ha*b
  apply ContinuousLinearMap.ext
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h.filter_apply,h.filter_apply,
    ← b.integral_comp_comm (h.filter_int k ha y)]
  apply integral_congr_ae
  filter_upwards with t
  rw [_root_.map_smul,← mul_apply_eq_comp,(commutant_iff.mp hb _ (h.mem t ha)).eq,
    mul_apply_eq_comp]

theorem BetaSource.filter_act (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (t : ℝ) :
    h.act t (h.filter k ha)=h.filter k (h.mem t ha) := by
  refine h.avg_act t k (h.family ha) (h.family (h.mem t ha)) (fun s => h.mem s ha)
    (fun s => ?_) (h.filter_mem k ha) (h.filter_mem k (h.mem t ha))
  change h.act s (h.act t a) = h.act t (h.act s a)
  rw [← h.act_add _ _ ha,← h.act_add _ _ ha,add_comm t s]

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

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

theorem BetaSource.filter_star (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) :
    star (h.filter k ha)=h.filter (azConjTransfer k) (star_mem ha) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    h.filter_apply,h.filter_apply]
  rw [← inner_conj_symm,← innerSL_apply_apply ℂ y,
    ← (innerSL ℂ y).integral_comp_comm (h.filter_int k ha z),← integral_conj,
    ← innerSL_apply_apply ℂ z,← (innerSL ℂ z).integral_comp_comm
      (h.filter_int (azConjTransfer k) (star_mem ha) y)]
  apply integral_congr_ae
  filter_upwards with t
  change (starRingEnd ℂ) ⟪y,k.w t • h.act t a z⟫_ℂ =
    ⟪z,star (k.w t) • h.act t (star a) y⟫_ℂ
  rw [inner_conj_symm,inner_smul_left,inner_smul_right,h.map_star _ ha,adj_pair]
  rfl

theorem BetaSource.filter_support (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (hu : u ∈ 𝓑) (hc : ∀ b ∈ 𝓑, Commute u b) (hua : u*a=a) :
    u*h.filter k ha=h.filter k ha := by
  apply ContinuousLinearMap.ext
  intro y
  rw [mul_apply_eq_comp,h.filter_apply,← u.integral_comp_comm (h.filter_int k ha y)]
  apply integral_congr_ae
  filter_upwards with t
  rw [_root_.map_smul,← mul_apply_eq_comp,← h.central_fix t hu hc,← h.map_mul _ hu ha,hua]

theorem BetaSource.act_azFilter (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (t : ℝ) :
    h.act t (azFilter d.freq_system k a)=azFilter d.freq_system k (h.act t a) := by
  refine h.avg_act t k (azOrbit d.m d.freq_system.dense a)
    (azOrbit d.m d.freq_system.dense (h.act t a)) ?_ ?_
    (azFilterMem d.freq_system k ha) (azFilterMem d.freq_system k (h.mem t ha))
  · intro s
    change d.m.U s * a * d.m.U (-s) ∈ 𝓑
    rw [← d.m.star_U]
    exact d.stable_conjugate s a ha
  intro s
  simpa only [StandardModular.spin,d.m.star_U,azOrbit] using (h.spin t s ha).symm

end PureSW
end
