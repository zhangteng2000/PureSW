import SWStart.BetaFilter
import SWStart.PacketSignal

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

variable {α ε M δ : ℝ} {c : ℂ}

theorem beta_sq_int {k : ℝ → ℝ} (hk : Integrable k)
    {v : ℝ → H} (hc : Continuous v) {B : ℝ} (hb : ∀ s, ‖v s‖ ≤ B) :
    Integrable (fun t => k t * ‖v t‖^2) := by
  refine hk.mul_bdd (hc.norm.pow 2).aestronglyMeasurable (c := B^2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

theorem beta_integral_bound {F A B C : ℝ → ℝ}
    (ha : Integrable A) (hb : Integrable B) (hc : Integrable C)
    (hf : ∀ t, 0 ≤ F t)
    (hh : ∀ t, F t ≤ 2 * A t + 4 * B t + 4 * α^2 * C t) :
    (∫ t, F t) ≤ 2 * (∫ t, A t) + 4 * (∫ t, B t) + 4 * α^2 * (∫ t, C t) := by
  have hi := (ha.const_mul 2).add (hb.const_mul 4)
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (ha.const_mul 2) (hb.const_mul 4)]
  have hh' : Integrable (fun t => 2*A t + 4*B t) := hi
  rw [← integral_add hh' (hc.const_mul (4*α^2))]
  exact integral_mono_of_nonneg (ae_of_all _ hf)
    (hh'.add (hc.const_mul _)) (ae_of_all _ hh)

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

variable {α ε M δ : ℝ} {c : ℂ}

theorem beta_phase_arith {A B C P Q V : ℝ} (hv : 0<V)
    (ha : A / V ≤ ε) (hb : B ≤ α * P) (hc : C ≤ Q) :
    2*A + 4*B + 4*α^2*C ≤ 2*ε*V + 4*α*P + 4*α^2*Q := by
  rw [div_le_iff₀ hv] at ha
  rw [mul_assoc 2 ε V,mul_assoc 4 α P]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
      (mul_le_mul_of_nonneg_left hb (by norm_num))) (mul_le_mul_of_nonneg_left hc (by positivity))

theorem beta_narrow_even (hδ : 0<δ) (t : ℝ) :
    ‖(azNarrow δ hδ).w (-t)‖^2 = ‖(azNarrow δ hδ).w t‖^2 := by
  simp only [azNarrowWeight,azSinc,mul_neg,Real.cos_neg,neg_sq]

end PureSW
end
