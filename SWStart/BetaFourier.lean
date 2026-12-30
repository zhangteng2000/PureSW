import SWStart.BetaTest
import SWStart.FejerEnergy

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

theorem beta_tri_limit {f : ℝ → H} (h : Continuous f) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B)
    (t : ℝ) :
    Tendsto (fun r => ∫ v, (azTri r (t-v):ℂ) • f v) (𝓝[>] (0:ℝ)) (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hv⟩ := Metric.continuousAt_iff.mp h.continuousAt (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hδ)]
    with r hr hrδ
  change 0 < r at hr
  have hi : Integrable (fun v => (azTri r (t-v):ℂ)) := (azTriInt r t).ofReal (𝕜 := ℂ)
  have h1 : Integrable (fun v => (azTri r (t-v):ℂ) • f v) :=
    hi.smul_bdd B h.aestronglyMeasurable (ae_of_all _ hb)
  let L := ContinuousLinearMap.toSpanSingleton ℂ (f t)
  have h2 : Integrable (fun v => (azTri r (t-v):ℂ) • f t) := L.integrable_comp hi
  have hc : (∫ v, (azTri r (t-v):ℂ) • f t) = f t := by
    have he := L.integral_comp_comm hi
    rw [integral_complex_ofReal,azTriMass hr,Complex.ofReal_one] at he
    exact he.trans (one_smul ℂ (f t))
  calc
    _ = ‖∫ v, ((azTri r (t-v):ℂ) • f v - (azTri r (t-v):ℂ) • f t)‖ := by
      rw [dist_eq_norm,integral_sub h1 h2,hc]
    _ ≤ ∫ v, azTri r (t-v) * (ε/2) := by
      refine norm_integral_le_of_norm_le ((azTriInt r t).mul_const _) (ae_of_all _ fun v => ?_)
      rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
      by_cases hv' : r ≤ |t-v|
      · rw [azTriZero hv',zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (azTriNonneg hr _)
      rw [← dist_eq_norm]
      exact (hv (by rw [dist_comm,Real.dist_eq]; exact (not_le.mp hv').trans hrδ)).le
    _ < ε := by rw [integral_mul_const,azTriMass hr,one_mul]; linarith


theorem beta_tri_bound (A : AzFamily H) {r : ℝ} (hr : 0<r) (t : ℝ) (y : H) :
    ‖∫ v, (azTri r (t-v):ℂ) • A.T v y‖ ≤ A.bound*‖y‖ := by
  have hi := (azTriInt r t).mul_const (A.bound*‖y‖)
  apply (norm_integral_le_of_norm_le hi _).trans
  · rw [integral_mul_const,azTriMass hr,one_mul]
  apply ae_of_all
  intro v
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
  exact mul_le_mul_of_nonneg_left (A.norm _ _) (azTriNonneg hr _)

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

theorem beta_tri_prod (A : AzFamily H) {w : ℝ → H} (hw : Integrable w)
    {r : ℝ} (hr : 0<r) :
    Integrable (fun z : ℝ × ℝ => (azTri r (z.1-z.2):ℂ) • A.T z.1 (w z.2))
      (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × ℝ => (azTri r (z.1-z.2):ℂ)) :=
    Complex.continuous_ofReal.comp ((azTriCont _).comp (continuous_fst.sub continuous_snd))
  have hi := (azTriProduct hw.norm hr).mul_const A.bound
  apply hi.mono'
  · exact hc.aestronglyMeasurable.smul (A.joint.comp_aestronglyMeasurable
      (continuous_fst.aestronglyMeasurable.prodMk hw.aestronglyMeasurable.comp_snd))
  apply ae_of_all
  intro z
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
  change _ ≤ azTri r (z.1-z.2) * ‖w z.2‖ * A.bound
  rw [mul_assoc,mul_comm ‖w z.2‖]
  exact mul_le_mul_of_nonneg_left (A.norm _ _) (azTriNonneg hr _)

theorem beta_tri_zero (A : AzFamily H) {w : ℝ → H} (hw : Integrable w)
    (hz : ∀ s, (∫ t, azChar s t • w t) = 0)
    {r : ℝ} (hr : 0<r) (u : ℝ) :
    (∫ v, (azTri r (u-v):ℂ) • A.T u (w v)) = 0 := by
  have hi (s : ℝ) : azHFT w s = 0 := by
    have h (t : ℝ) : azChar (-t) s = azChar (-s) t := by
      unfold azChar
      rw [neg_mul,neg_mul,mul_comm t]
    simpa only [azHFT,h] using hz (-s)
  have he := (azFejerInversion hw hr u).symm
  simp only [hi,smul_zero,integral_zero] at he
  have hb : ∀ v : ℝ, ‖(azTri r (u-v):ℂ)‖ ≤ (∫ t, azTent r t)⁻¹ * r := by
    intro v
    rw [Complex.norm_real,Real.norm_of_nonneg (azTriNonneg hr _)]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self r (abs_nonneg _)) hr.le)
      (inv_nonneg.mpr (azTentMassPos hr).le)
  have hv : Integrable (fun v => (azTri r (u-v):ℂ) • w v) :=
    hw.bdd_smul _ ((azTriInt r u).ofReal (𝕜:=ℂ)).aestronglyMeasurable (ae_of_all _ hb)
  simpa only [he,map_zero,_root_.map_smul] using (A.T u).integral_comp_comm hv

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

theorem beta_fourier_zero (A : AzFamily H) {w : ℝ → H} (hw : Integrable w)
    (hz : ∀ s, (∫ t, azChar s t • w t) = 0) :
    (∫ t, A.T t (w t)) = 0 := by
  let F (r v : ℝ) := ∫ u, (azTri r (u-v):ℂ) • A.T u (w v)
  have h (r : ℝ) (hr : 0<r) : (∫ v, F r v)=0 := by
    unfold F
    rw [← integral_integral_swap (beta_tri_prod A hw hr)]
    simp only [beta_tri_zero A hw hz hr,integral_zero]
  have hi : Tendsto (fun r => ∫ v, F r v) (𝓝[>] (0:ℝ)) (𝓝 (∫ t, A.T t (w t))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => A.bound * ‖w t‖)
      (F := F) _ _ (hw.norm.const_mul A.bound)
    · apply ae_of_all
      intro v
      have he (r u : ℝ) : azTri r (u-v)=azTri r (v-u) := azTriSymm _ _ _
      simp only [F,he]
      exact beta_tri_limit (A.cont (w v)) (fun t => A.norm t (w v)) v
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (beta_tri_prod A hw hr).integral_prod_right.aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply ae_of_all
    intro v
    have he (u : ℝ) : azTri r (u-v)=azTri r (v-u) := azTriSymm _ _ _
    simp only [F,he]
    exact beta_tri_bound A hr v (w v)
  apply tendsto_nhds_unique hi
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h r hr).symm

end PureSW
end
