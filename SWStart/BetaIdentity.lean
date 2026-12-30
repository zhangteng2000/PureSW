import SWStart.BetaFlat
import SWStart.PulseColumn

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

theorem BetaSource.flat_estimate (h : BetaSource d e) (ha : a ∈ 𝓑) (s : ℝ)
    {r : ℝ} (hr : 0<r) (hr' : r≤1) (hf : h.filter (betaFlat r hr) ha=a) (y : H) :
    ‖h.act s a y - a y‖^2 ≤ (∫ t, azEnvelopeErr |s| r t)^2 * (‖a‖*‖y‖)^2 := by
  have hi := azPulseErrorColumn (ι:=Unit) (v := fun _ t => h.act t a y)
    (abs_nonneg s) hr hr' (s := fun _ => s) (p := fun _ => 0) (fun _ => le_rfl)
    (fun _ => h.shift_int ha _ y) (fun _ => h.shift_eq ha _ hf y)
    (sq_nonneg (‖a‖*‖y‖)) (fun t => by
      rw [Fintype.sum_unique]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.estimate ha y t) _)
  simpa only [Fintype.sum_unique,h.at_zero ha,azChar,zero_mul,Complex.ofReal_zero,
    Complex.exp_zero,one_smul] using hi

theorem BetaSource.fixed_of_flat (h : BetaSource d e) (ha : a ∈ 𝓑) (s : ℝ)
    (hf : ∀ r (hr : 0<r), h.filter (betaFlat r hr) ha=a) : h.act s a=a := by
  apply ContinuousLinearMap.ext
  intro y
  have hi := ((azEnvelopeErrLim (abs_nonneg s)).pow 2).mul_const ((‖a‖*‖y‖)^2)
  rw [zero_pow (by decide : 2≠0),zero_mul] at hi
  have hl : ‖h.act s a y-a y‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hi
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with r hr hr'
    exact h.flat_estimate ha s hr (le_of_lt hr') (hf r hr) y
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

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

theorem BetaSource.flat_eq (h : BetaSource d e) (hs : BetaPhase h) (ha : a ∈ 𝓑)
    (hea : e*a=a) (s : ℝ) (hs' : 0<s) : h.filter (betaFlat s hs') ha=a := by
  apply ContinuousLinearMap.ext
  intro y
  refine tendsto_nhds_unique (f := fun _ : ℝ => h.filter (betaFlat s hs') ha y)
    (l := atTop) tendsto_const_nhds ?_
  apply (h.flat_limit ha y).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [← h.flat_scale ha y hr]
  have hh : h.filter (betaFlat r hr) ha = h.filter (betaFlat s hs') ha := by
    apply h.filter_eq_of_off ha (fun _ hp => h.zero_off hs ha hea hp)
    filter_upwards [betaFlat_one hr,betaFlat_one hs'] with t ht hu
    exact ht.trans hu.symm
  rw [hh]

theorem BetaSource.fixed_of_phase (h : BetaSource d e) (hs : BetaPhase h)
    (s : ℝ) (a : H →L[ℂ] H) (ha : a ∈ 𝓑) : h.act s a=a := by
  apply h.recover ha s
  have hm := (𝓑).mul_mem h.central.mem ha
  have he : e*(e*a)=e*a := by rw [← mul_assoc,h.central.idem]
  exact h.fixed_of_flat hm _ (h.flat_eq hs hm he)

end PureSW
end
