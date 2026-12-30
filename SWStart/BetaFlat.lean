import SWStart.BetaPhase
import SWStart.PulseEnvelope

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
variable {h : BetaSource d e}

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

variable {k : AzTransfer} {W : ℝ → H}

theorem BetaSource.support (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    h.act t (e*a) = e*h.act t a := by
  rw [h.map_mul _ h.central.mem ha,h.central_fix _ h.central.mem h.central.comm]

theorem BetaSource.recover (h : BetaSource d e) (ha : a ∈ 𝓑) (t : ℝ)
    (hh : h.act t (e*a) = e*a) : h.act t a = a := by
  rw [h.support t ha] at hh
  exact beta_split hh (h.outside t ha)

theorem BetaSource.zero_on (h : BetaSource d e) (t : ℝ) :
    h.act t 0 = 0 := h.central_fix t (𝓑).zero_mem (fun _ _ => Commute.zero_left _)

def betaFlat (r : ℝ) (hr : 0 < r) := azFlat 0 r (2*r) hr.le (by linarith)

theorem betaFlat_one {r : ℝ} (hr : 0<r) : ∀ᶠ t in 𝓝 (0:ℝ), (betaFlat r hr).f t=1 := by
  filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
  exact azFlatOne 0 hr.le (show r < 2*r by linarith) t (ball_subset_closedBall ht)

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
variable {h : BetaSource d e}

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

variable {k : AzTransfer} {W : ℝ → H}

theorem betaFlat_scale {r : ℝ} (hr : 0<r) (t : ℝ) :
    (betaFlat r hr).w t = (r:ℂ) * (betaFlat 1 one_pos).w (r*t) := by
  unfold betaFlat
  rw [azPulseScale hr,azPulseScale (δ:=1) one_pos]
  simp only [azChar,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    azRescale,one_mul,← Complex.ofReal_mul]
  congr 1
  ring

theorem BetaSource.flat_scale (h : BetaSource d e) (ha : a ∈ 𝓑) (y : H)
    {r : ℝ} (hr : 0<r) :
    h.filter (betaFlat r hr) ha y =
    ∫ t, (betaFlat 1 one_pos).w t • h.act (t/r) a y := by
  let F := fun t => (betaFlat 1 one_pos).w t • h.act (t/r) a y
  have hm : Measurable (fun t => r*t) := by fun_prop
  have hf : AEStronglyMeasurable F (Measure.map (fun t => r*t) volume) := by
    rw [azRescaleMap hr]
    exact ((betaFlat 1 one_pos).int.aestronglyMeasurable.smul
      ((h.cont_act ha y).comp (continuous_id.div_const r)).aestronglyMeasurable).smul_measure _
  have hi := integral_map (μ:=volume) (f:=F) hm.aemeasurable hf
  rw [azRescaleMap hr,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at hi
  have hl (t : ℝ) : (betaFlat r hr).w t • h.act t a y = r • F (r*t) := by
    unfold F
    rw [betaFlat_scale hr,mul_smul,Complex.coe_smul,mul_div_cancel_left₀ _ hr.ne']
  rw [h.filter_apply]
  simp only [hl]
  rw [integral_smul,← hi,smul_inv_smul₀ hr.ne']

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
variable {h : BetaSource d e}

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

variable {k : AzTransfer} {W : ℝ → H}

theorem BetaSource.shift_int (h : BetaSource d e) (ha : a ∈ 𝓑) (k : AzTransfer)
    (y : H) (s : ℝ) : Integrable (fun t => k.w t • h.act (s+t) a y) := by
  simp only [h.act_add _ _ ha]
  exact h.filter_int k (h.mem s ha) y

theorem BetaSource.shift_eq (h : BetaSource d e) (ha : a ∈ 𝓑) (k : AzTransfer)
    (hf : h.filter k ha=a) (y : H) (s : ℝ) :
    h.act s a y = ∫ t, k.w t • h.act (s+t) a y := by
  simp only [h.act_add _ _ ha]
  rw [← h.filter_apply k (h.mem s ha),← h.filter_act k ha,hf]

theorem BetaSource.estimate (h : BetaSource d e) (ha : a ∈ 𝓑)
    (y : H) (s : ℝ) : ‖h.act s a y‖ ≤ ‖a‖ * ‖y‖ := by
  simpa only [h.norm_act _ ha] using (h.act s a).le_opNorm y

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
variable {h : BetaSource d e}

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

variable {k : AzTransfer} {W : ℝ → H}

theorem BetaSource.flat_limit (h : BetaSource d e) (ha : a ∈ 𝓑) (y : H) :
    Tendsto (fun r : ℝ => ∫ t, (betaFlat 1 one_pos).w t • h.act (t/r) a y)
      atTop (𝓝 (a y)) := by
  let k := betaFlat 1 one_pos
  have ht := (ContinuousLinearMap.toSpanSingleton ℂ (a y)).integral_comp_comm
    (azCharIntegrable k.int 0)
  have hz (t : ℝ) : azChar 0 t=1 := by simp [azChar]
  rw [k.transform,(betaFlat_one one_pos).self_of_nhds] at ht
  simp only [hz,mul_one,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at ht
  conv_rhs => rw [← ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖k.w t‖ * (‖a‖*‖y‖))
    _ _ (k.int.norm.mul_const _)
  · filter_upwards with t
    have hi : Tendsto (fun r : ℝ => t/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h' := ((h.cont_act ha y).tendsto 0).comp hi
    simp only [h.at_zero ha] at h'
    exact tendsto_const_nhds.smul h'
  · filter_upwards with r
    exact k.int.aestronglyMeasurable.smul
      ((h.cont_act ha y).comp (continuous_id.div_const r)).aestronglyMeasurable
  filter_upwards with r
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h.estimate ha y (t/r)) (norm_nonneg _)

end PureSW
end
