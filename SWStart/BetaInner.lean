import SWStart.BetaIsometry
import SWStart.SpectralWindow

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

theorem BetaSource.inner_re (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) :
    (⟪h.act t a x,h.act t b x⟫_ℂ).re = (⟪a x,b x⟫_ℂ).re := by
  have hi := congrArg (fun r : ℝ => r^2) (h.norm_unit t ((𝓑).add_mem ha hb))
  change ‖h.act t (a+b) x‖^2=‖(a+b) x‖^2 at hi
  rw [h.map_add t ha hb,add_apply,add_apply,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),
    h.norm_unit t ha,h.norm_unit t hb] at hi
  change ‖a x‖^2 + 2 * (⟪h.act t a x,h.act t b x⟫_ℂ).re + ‖b x‖^2 =
    ‖a x‖^2 + 2 * (⟪a x,b x⟫_ℂ).re + ‖b x‖^2 at hi
  linarith only [hi]

theorem BetaSource.inner (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) :
    ⟪h.act t a x,h.act t b x⟫_ℂ = ⟪a x,b x⟫_ℂ := by
  apply Complex.ext (h.inner_re t ha hb)
  have hi := h.inner_re t ha ((𝓑).smul_mem hb Complex.I)
  rw [h.map_smul t hb,smul_apply,smul_apply,inner_smul_right,inner_smul_right,
    Complex.I_mul_re,Complex.I_mul_re] at hi
  exact neg_injective hi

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

theorem beta_test_eq
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑)
    (ht : ∀ c ∈ 𝓑, ⟪c x,a x⟫_ℂ = ⟪c x,b x⟫_ℂ) : a x=b x := by
  have he := ht _ ((𝓑).sub_mem ha hb)
  have h₀ : ⟪a x-b x,a x-b x⟫_ℂ = 0 := by
    rw [inner_sub_right,← sub_apply,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)

theorem BetaSource.move_inner (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) :
    ⟪a x,h.act t b x⟫_ℂ = ⟪h.act (-t) a x,b x⟫_ℂ := by
  have hi := h.inner (-t) ha (h.mem t hb)
  rwa [h.cancel t hb,eq_comm] at hi

theorem BetaSource.avg_act (h : BetaSource d e) (t : ℝ) (g : AzTransfer) (A C : AzFamily H)
    (hA : ∀ r, A.T r ∈ 𝓑) (hC : ∀ r, C.T r = h.act t (A.T r))
    (ha : azAvg g A ∈ 𝓑) (hb : azAvg g C ∈ 𝓑) :
    h.act t (azAvg g A)=azAvg g C := by
  apply d.codense.separate (h.mem t ha).1 hb.1
  apply beta_test_eq (h.mem t ha) hb
  intro b hB
  rw [h.move_inner t hB ha,azAvgApply,azAvgApply,← innerSL_apply_apply ℂ,
    ← (innerSL ℂ _).integral_comp_comm (azAvgInt g A x),← innerSL_apply_apply ℂ,
    ← (innerSL ℂ _).integral_comp_comm (azAvgInt g C x)]
  apply integral_congr_ae
  filter_upwards with r
  rw [innerSL_apply_apply,innerSL_apply_apply,hC,inner_smul_right,inner_smul_right,
    h.move_inner t hB (hA r)]

end PureSW
end
