import SWStart.BetaAction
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

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

omit [CompleteSpace H] in
theorem AzFamily.joint (A : AzFamily H) : Continuous (fun z : ℝ × H => A.T z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp
    (continuous_snd.tendsto z)).const_mul A.bound
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    (((A.cont z.2).comp continuous_fst).tendsto z)
  have h₃ := h₁.add h₂
  rw [mul_zero,zero_add] at h₃
  apply squeeze_zero (fun _ => norm_nonneg _) _ h₃
  intro u
  calc
    _ = ‖A.T u.1 (u.2-z.2)+(A.T u.1 z.2-A.T z.1 z.2)‖ := by
      rw [map_sub,sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (A.norm _ _) le_rfl)

omit [CompleteSpace H] in
theorem AzFamily.int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : AzFamily H) {w : α → H} {g : α → ℝ}
    (hw : Integrable w μ) (hg : AEStronglyMeasurable g μ) :
    Integrable (fun t => A.T (g t) (w t)) μ :=
  (hw.norm.const_mul A.bound).mono'
    (A.joint.comp_aestronglyMeasurable (hg.prodMk hw.aestronglyMeasurable))
    (ae_of_all _ fun t => A.norm _ _)

omit [CompleteSpace H] in
theorem AzFamily.int_self (A : AzFamily H) {w : ℝ → H} (hw : Integrable w) :
    Integrable (fun t => A.T t (w t)) :=
  A.int hw (continuous_id.aestronglyMeasurable (μ := volume))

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

def BetaTest (A : ℝ → H →L[ℂ] H) (p q : ℝ) : Prop :=
  ∀ w : ℝ → H, Integrable w →
    (∀ s ∈ Metric.closedBall p q, (∫ t, azChar s t • w t) = 0) →
    (∫ t, A t (w t)) = 0

def BetaSource.band (h : BetaSource d e) (p q : ℝ) (a : H →L[ℂ] H) : Prop :=
  0 ≤ q ∧ BetaTest (fun t => h.act t a) p q ∧ BetaTest (fun t => h.act t (star a)) (-p) q

theorem BetaTest.mono {A : ℝ → H →L[ℂ] H} (ha : BetaTest A p q)
    (hi : Metric.closedBall p q ⊆ Metric.closedBall r s) : BetaTest A r s :=
  fun w hw hf => ha w hw (fun t ht => hf t (hi ht))

theorem BetaTest.mul {A : ℝ → H →L[ℂ] H} {C : AzFamily H}
    (ha : BetaTest A p q) (hb : BetaTest C.T r s) :
    BetaTest (fun t => A t * C.T t) (p+r) (q+s) := by
  intro w hw hf
  change (∫ t, A t (C.T t (w t))) = 0
  apply ha _ (C.int_self hw)
  intro v hv
  have hm : Integrable (fun t => azChar v t • w t) :=
    hw.bdd_smul 1 (azCharCont v).aestronglyMeasurable
      (ae_of_all _ fun t => (azCharNorm _ _).le)
  have hi : ∀ u ∈ Metric.closedBall r s, (∫ t, azChar u t • (azChar v t • w t)) = 0 := by
    intro u hu
    simp only [← mul_smul,azCharAdd]
    apply hf
    rw [add_comm u v,Metric.mem_closedBall]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add hv hu)
  simpa only [_root_.map_smul] using hb _ hm hi

end PureSW
end
