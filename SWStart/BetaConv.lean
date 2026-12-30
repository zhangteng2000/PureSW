import SWStart.BetaFourier
import SWStart.BetaFilter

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

theorem beta_shift (F : ℝ → H) (u : ℝ) : (∫ t, F (t+u))=∫ t, F t :=
  (measurePreserving_add_right volume u).integral_comp
    (Homeomorph.addRight u).isClosedEmbedding.measurableEmbedding _

theorem beta_prod_int (k : AzTransfer) (hw : Integrable W) :
    Integrable (fun z : ℝ × ℝ => k.w (z.1-z.2) • W z.2) (volume.prod volume) :=
  (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    (k.int.smul_prod hw)

def betaConv (k : AzTransfer) (W : ℝ → H) (t : ℝ) :=
  ∫ v, k.w (t-v) • W v

theorem beta_conv_int (k : AzTransfer) (hw : Integrable W) :
    Integrable (betaConv k W) := (beta_prod_int k hw).integral_prod_left

theorem beta_conv_test (k : AzTransfer) (A : AzFamily H) (hw : Integrable W) :
    (∫ t, A.T t (betaConv k W t)) =
      ∫ v, ∫ u, k.w u • A.T (u+v) (W v) := by
  have hi : Integrable (Function.uncurry (fun t v => A.T t (k.w (t-v) • W v)))
      (volume.prod volume) := A.int (beta_prod_int k hw) continuous_fst.aestronglyMeasurable
  calc
    _ = ∫ t, ∫ v, A.T t (k.w (t-v) • W v) := by
      apply integral_congr_ae
      filter_upwards [(beta_prod_int k hw).prod_right_ae] with t ht
      exact ((A.T t).integral_comp_comm ht).symm
    _ = ∫ v, ∫ t, A.T t (k.w (t-v) • W v) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      rw [← beta_shift (fun t => A.T t (k.w (t-v) • W v)) v]
      simp only [add_sub_cancel_right,_root_.map_smul]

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

def betaCharFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : ℝ) : AzFamily H where
  T t := azChar s t • 1
  cont y := by
    simp only [smul_apply,one_apply_eq_self]
    exact (azCharCont s).smul (continuous_const (y:=y))
  bound := 1
  nonneg := zero_le_one
  norm t y := by
    rw [smul_apply,one_apply_eq_self,norm_smul,azCharNorm]

theorem beta_char_int (s : ℝ) (hw : Integrable W) :
    Integrable (fun t => azChar s t • W t) :=
  hw.bdd_smul 1 (azCharCont s).aestronglyMeasurable
    (ae_of_all _ fun t => (azCharNorm _ _).le)

theorem beta_conv_char (k : AzTransfer) (s : ℝ) (hw : Integrable W) :
    (∫ t, azChar s t • betaConv k W t) = k.f s • (∫ t, azChar s t • W t) := by
  have hi := beta_conv_test k (betaCharFamily H s) hw
  simp only [betaCharFamily,smul_apply,one_apply_eq_self] at hi
  rw [hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  have hs (t : ℝ) : azChar s (t+v) = azChar s t * azChar s v := by
    unfold azChar
    rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  let L := ContinuousLinearMap.toSpanSingleton ℂ (azChar s v • W v)
  have he := L.integral_comp_comm (azCharIntegrable k.int s)
  rw [k.transform] at he
  change (∫ t, (k.w t * azChar s t) • (azChar s v • W v)) =
    k.f s • (azChar s v • W v) at he
  simpa only [hs,← mul_smul,← mul_assoc] using he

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

theorem BetaSource.filter_conv (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (hw : Integrable W) :
    (∫ t, h.act t (h.filter k ha) (W t)) = ∫ t, h.act t a (betaConv k W t) := by
  have hi := (beta_conv_test k (h.family ha) hw).symm
  change _ = ∫ t, (h.family ha).T t (betaConv k W t)
  rw [← hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [h.filter_act,h.filter_apply]
  apply integral_congr_ae
  filter_upwards with u
  change k.w u • h.act u (h.act t a) (W t) = k.w u • h.act (u+t) a (W t)
  rw [← h.act_add _ _ ha,add_comm t u]

theorem BetaSource.filter_test (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (hk : ∀ r, r ∉ Metric.closedBall p q → k.f r=0) :
    BetaTest (fun t => h.act t (h.filter k ha)) p q := by
  intro w hw hz
  rw [h.filter_conv _ ha hw]
  apply beta_fourier_zero (h.family ha) (beta_conv_int k hw)
  intro r
  rw [beta_conv_char k r hw]
  by_cases hr : r ∈ Metric.closedBall p q
  · rw [hz _ hr,smul_zero]
  rw [hk _ hr,zero_smul]

theorem BetaSource.filter_band (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (hq : 0 ≤ q) (hk : ∀ r, r ∉ Metric.closedBall p q → k.f r=0) :
    h.band p q (h.filter k ha) := by
  refine ⟨hq,h.filter_test k ha hk,?_⟩
  rw [h.filter_star]
  apply h.filter_test
  intro r hr
  change star (k.f (-r))=0
  rw [star_eq_zero]
  apply hk
  rw [Metric.mem_closedBall,Real.dist_eq,show -r-p= -(r+p) by ring,abs_neg]
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_neg_eq_add] using hr

end PureSW
end
