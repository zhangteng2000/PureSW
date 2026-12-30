import SWStart.BetaTest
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

theorem BetaSource.band.star (hh : h.band p q a) : h.band (-p) q (star a) := by
  refine ⟨hh.1,hh.2.2,?_⟩
  rw [star_star,neg_neg]
  exact hh.2.1

theorem BetaSource.band.mono (hh : h.band p q a)
    (hi : Metric.closedBall p q ⊆ Metric.closedBall r s) : h.band r s a := by
  have hs := hi (Metric.mem_closedBall_self hh.1)
  refine ⟨(dist_nonneg.trans hs),hh.2.1.mono hi,hh.2.2.mono ?_⟩
  intro u hu
  have hv : -u ∈ Metric.closedBall p q := by
    rw [Metric.mem_closedBall,Real.dist_eq,show -u-p = -(u+p) by ring,abs_neg]
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_neg_eq_add] using hu
  have he := hi hv
  rw [Metric.mem_closedBall,Real.dist_eq,show -u-r = -(u+r) by ring,abs_neg] at he
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_neg_eq_add] using he

theorem BetaTest.sandwich {A : ℝ → H →L[ℂ] H}
    (ha : BetaTest A p q) (u v : H →L[ℂ] H) (hA : ∃ f : AzFamily H, f.T = A) :
    BetaTest (fun t => u * A t * v) p q := by
  rintro w hw hf
  obtain ⟨f,rfl⟩ := hA
  have hv : Integrable (fun t => v (w t)) := v.integrable_comp hw
  have hz : ∀ s ∈ Metric.closedBall p q, (∫ t, azChar s t • v (w t)) = 0 := by
    intro s hs
    have hi : Integrable (fun t => azChar s t • w t) :=
      hw.bdd_smul 1 (azCharCont _).aestronglyMeasurable
        (ae_of_all _ fun t => (azCharNorm _ _).le)
    simpa only [_root_.map_smul,hf s hs,map_zero] using v.integral_comp_comm hi
  simpa only [mul_apply_eq_comp,ha _ hv hz,map_zero] using u.integral_comp_comm (f.int_self hv)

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

theorem BetaSource.band.mul (h₁ : h.band p q a) (h₂ : h.band r s b) (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) :
    h.band (p+r) (q+s) (a*b) := by
  refine ⟨add_nonneg h₁.1 h₂.1,?_,?_⟩
  · simp only [h.map_mul _ ha hb]
    exact h₁.2.1.mul (C := h.family hb) h₂.2.1
  rw [star_mul,neg_add_rev,add_comm q s]
  simp only [h.map_mul _ (star_mem hb) (star_mem ha)]
  exact h₂.2.2.mul (C := h.family (star_mem ha)) h₁.2.2

theorem BetaSource.band.spin (hh : h.band p q a) (ha : a ∈ 𝓑) (r : ℝ) :
    h.band p q (d.spin r a) := by
  refine ⟨hh.1,?_,?_⟩
  · simp only [h.spin _ _ ha]
    exact hh.2.1.sandwich (d.m.U r) (Star.star (d.m.U r)) ⟨h.family ha,rfl⟩
  rw [d.spin_star]
  simp only [h.spin _ _ (star_mem ha)]
  exact hh.2.2.sandwich (d.m.U r) (Star.star (d.m.U r)) ⟨h.family (star_mem ha),rfl⟩

theorem BetaSource.band.cut (hh : h.band p q a) (ha : a ∈ 𝓑)
    (hu : FreqCenterProj 𝓑 u) : h.band p q (u*a) := by
  have he (t : ℝ) : h.act t u=u := h.central_fix t hu.mem (commutant_iff.mp hu.com)
  refine ⟨hh.1,?_,?_⟩
  · simp only [h.map_mul _ hu.mem ha,he]
    simpa only [mul_one] using hh.2.1.sandwich u 1 ⟨h.family ha,rfl⟩
  rw [star_mul,hu.sa]
  simp only [h.map_mul _ (star_mem ha) hu.mem,he]
  simpa only [one_mul] using hh.2.2.sandwich 1 u ⟨h.family (star_mem ha),rfl⟩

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

def StandardModular.unit_family (m : StandardModular R x) : AzFamily H where
  T := m.m.U
  cont := m.m.U_cont m.dense_F
  bound := 1
  nonneg := zero_le_one
  norm t y := by rw [unitary_preserves_norm (m.m.unitary t),one_mul]

theorem beta_spin_int (k : AzTransfer) (m : StandardModular R x) (A : AzFamily H)
    {w : ℝ → H} (hw : Integrable w) :
    Integrable (fun z : ℝ × ℝ => k.w z.1 • m.spin z.1 (A.T z.2) (w z.2))
      (volume.prod volume) := by
  let V := m.unit_family
  have hi := k.int.smul_prod hw
  have hv := V.int hi (continuous_fst.neg.aestronglyMeasurable)
  have ha := A.int hv (continuous_snd.aestronglyMeasurable)
  have hc := V.int ha (continuous_fst.aestronglyMeasurable)
  simpa only [Pi.neg_apply,V,StandardModular.unit_family,StandardModular.spin,m.m.star_U,mul_apply_eq_comp,
    _root_.map_smul] using hc

theorem BetaTest.spin_avg {m : StandardModular R x} {A : AzFamily H}
    (ha : BetaTest A.T p q) (k : AzTransfer) {B : ℝ → H →L[ℂ] H}
    (hb : ∀ t y, B t y = ∫ u, k.w u • m.spin u (A.T t) y) :
    BetaTest B p q := by
  intro w hw hf
  simp only [hb]
  have hi := beta_spin_int k m A hw
  rw [← integral_integral_swap hi]
  have hz (u : ℝ) : (∫ t, k.w u • m.spin u (A.T t) (w t)) = 0 := by
    have hv := (ha.sandwich (m.m.U u) (star (m.m.U u)) ⟨A,rfl⟩) w hw hf
    rw [integral_smul]
    change k.w u • (∫ t, (m.m.U u * A.T t * star (m.m.U u)) (w t))=0
    rw [hv,smul_zero]
  simp only [hz,integral_zero]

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

theorem BetaSource.test_filter (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hh : BetaTest (fun t => h.act t a) p q) (k : AzTransfer) :
    BetaTest (fun t => h.act t (azFilter d.freq_system k a)) p q := by
  apply BetaTest.spin_avg (A := h.family ha) (m:=d) hh k
  intro t y
  rw [h.act_azFilter _ ha,azFilterApply]
  simp only [StandardModular.spin,d.m.star_U,mul_apply_eq_comp]
  rfl

theorem BetaSource.band.filter (hh : h.band p q a) (ha : a ∈ 𝓑) (k : AzTransfer) :
    h.band p q (azFilter d.freq_system k a) := by
  refine ⟨hh.1,h.test_filter ha hh.2.1 k,?_⟩
  rw [azFilterAdjoint]
  exact h.test_filter (star_mem ha) hh.2.2 _

end PureSW
end
