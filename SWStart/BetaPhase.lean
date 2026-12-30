import SWStart.BetaSecond
import SWStart.FreqMixed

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

def BetaPhase (h : BetaSource d e) : Prop :=
  ∀ s t, FreqJointPoint d h.band e s t → FreqLattice s t

theorem BetaSource.filter_central (h : BetaSource d e) (hs : BetaPhase h) (ha : a ∈ 𝓑)
    (hea : e*a=a) (k : AzTransfer) (hp : q < |p|) (hq : 0 ≤ q)
    (hk : ∀ r, r ∉ Metric.closedBall p q → k.f r=0) :
    h.filter k ha ∈ commutantAlgebra 𝓑 :=
  h.second.center h.unit h.central.freq_proj hs (h.filter_mem k ha)
    (h.filter_support k ha h.central.mem h.central.comm hea) hq hp
    (h.filter_band k ha hq hk)

theorem BetaSource.filter_fixed (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hc : a ∈ commutantAlgebra 𝓑) (k : AzTransfer) :
    h.filter k ha=k.f 0 • a := by
  ext y
  rw [h.filter_apply,smul_apply]
  have ht := (ContinuousLinearMap.toSpanSingleton ℂ (a y)).integral_comp_comm
    (azCharIntegrable k.int 0)
  rw [k.transform] at ht
  have hc' (t : ℝ) := h.central_fix t ha (commutant_iff.mp hc)
  have hz (t : ℝ) : azChar 0 t=1 := by simp [azChar]
  simp only [hc']
  simp only [hz,mul_one] at ht
  exact ht

theorem BetaSource.zero_off (h : BetaSource d e) (hs : BetaPhase h) (ha : a ∈ 𝓑)
    (hea : e*a=a) {p : ℝ} (hp : p≠0) :
    ∃ k : AzTransfer, h.filter k ha=0 ∧ ∀ᶠ r in 𝓝 p, k.f r=1 := by
  let q := |p|/2
  have hq : 0<q := half_pos (abs_pos.mpr hp)
  let k := azFlat p (q/2) q (half_pos hq).le (half_lt_self hq)
  have hc := h.filter_central hs ha hea k (half_lt_self (abs_pos.mpr hp)) hq.le
    (azFlatZero p (half_pos hq).le (half_lt_self hq))
  refine ⟨k,?_,?_⟩
  · let L := (q+|p|)/2
    have hl : q<L := by unfold L q; linarith [abs_pos.mpr hp]
    let g := azFlat p q L hq.le hl
    have hb := h.filter_band k ha hq.le (azFlatZero p (half_pos hq).le (half_lt_self hq))
    have hi := h.filter_fix g (h.filter_mem k ha) hb.2.1 (azFlatOne p hq.le hl)
    have hz : g.f 0=0 := by
      apply azFlatZero
      rw [Metric.mem_closedBall,Real.dist_eq,zero_sub,abs_neg]
      unfold L q
      linarith [abs_pos.mpr hp]
    rw [h.filter_fixed _ hc,hz,zero_smul] at hi
    exact hi.symm
  filter_upwards [Metric.ball_mem_nhds p (half_pos hq)] with r hr
  exact azFlatOne p (half_pos hq).le (half_lt_self hq) _ (ball_subset_closedBall hr)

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

theorem BetaSource.filter_eq_of_off (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hz : ∀ p : ℝ, p≠0 → ∃ k : AzTransfer, h.filter k ha=0 ∧ ∀ᶠ r in 𝓝 p, k.f r=1)
    (k l : AzTransfer) (heq : ∀ᶠ t in 𝓝 (0:ℝ), k.f t=l.f t) :
    h.filter k ha=h.filter l ha := by
  obtain ⟨ρ,hρ,hk⟩ := k.support
  obtain ⟨σ,hσ,hl⟩ := l.support
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp heq
  let I : Set ℝ := Metric.closedBall (0:ℝ) (max ρ σ) \ Metric.ball (0:ℝ) δ
  have hi : IsCompact I := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hzero (r) (hr : r ∈ I) := hz r (by rintro rfl; exact hr.2 (Metric.mem_ball_self hδ))
  have hsame (r) (hr : r ∉ I) : k.f r=l.f r := by
    by_cases h : r ∈ Metric.ball (0:ℝ) δ
    · exact hδ' h
    have h' : r ∉ Metric.closedBall 0 (max ρ σ) := fun he => hr ⟨he,h⟩
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at h'
    rw [hk _ ((le_max_left _ _).trans_lt h'),hl _ ((le_max_right _ _).trans_lt h')]
  have ht (w : ℝ → H) (hw : Integrable w) :
      (∫ t, h.act t (h.filter k ha) (w t)) = ∫ t, h.act t (h.filter l ha) (w t) := by
    rw [h.filter_conv _ ha hw,h.filter_conv _ ha hw]
    have hk' := beta_conv_int k hw
    have hl' := beta_conv_int l hw
    have hf (r : ℝ) (hr : r ∉ I) :
        (∫ t, azChar r t • (betaConv k w t-betaConv l w t))=0 := by
      simp only [smul_sub]
      rw [integral_sub (beta_char_int r hk') (beta_char_int r hl'),
        beta_conv_char _ _ hw,beta_conv_char _ _ hw,hsame _ hr,sub_self]
    have hu := h.zero_cover ha I hi hzero (hk'.sub hl') hf
    have h₁ : Integrable (fun t => h.act t a (betaConv k w t)) := (h.family ha).int_self hk'
    have h₂ : Integrable (fun t => h.act t a (betaConv l w t)) := (h.family ha).int_self hl'
    simpa only [Pi.sub_apply,map_sub,integral_sub h₁ h₂,sub_eq_zero] using hu
  have hh : h.act 0 (h.filter k ha) = h.act 0 (h.filter l ha) :=
    beta_action_ext (h.family (h.filter_mem k ha)) (h.family (h.filter_mem l ha)) ht
  rwa [h.at_zero (h.filter_mem _ ha),h.at_zero (h.filter_mem _ ha)] at hh

end PureSW
end
