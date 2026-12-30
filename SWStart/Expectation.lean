import SWStart.NormalLocal
import SWStart.MixProjection
import SWStart.PacketFinish
import SWStart.BetaSource
import SWStart.BetaAction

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

def StandardModular.expect (d : StandardModular 𝓜 x) (a : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if ha : a ∈ 𝓜 then (stable_expectation d.codense ha).choose else 0

theorem StandardModular.expect_spec (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    d.expect a ∈ 𝓑 ∧ stableProjection 𝓜 x (a x) = d.expect a x ∧
      stableProjection 𝓜 x (star a x)=star (d.expect a) x := by
  classical
  rw [expect,dite_eq_left ha]
  exact (stable_expectation d.codense ha).choose_spec

theorem StandardModular.expect_mem (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    d.expect a ∈ 𝓑 := (d.expect_spec ha).1

theorem StandardModular.expect_apply (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    d.expect a x = stableProjection 𝓜 x (a x) := (d.expect_spec ha).2.1.symm

theorem StandardModular.expect_star (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    d.expect (star a)=star (d.expect a) := by
  apply d.codense.separate (d.expect_mem (star_mem ha)).1 (star_mem (d.expect_mem ha).1)
  rw [d.expect_apply (star_mem ha),(d.expect_spec ha).2.2]

theorem StandardModular.expect_left (d : StandardModular 𝓜 x) (ha : a ∈ 𝓑) (hb : b ∈ 𝓜) :
    d.expect (a*b)=a*d.expect b := by
  have ht := (𝓜).mul_mem ha.1 hb
  apply d.codense.separate (d.expect_mem ht).1 ((𝓜).mul_mem ha.1 (d.expect_mem hb).1)
  have hh : a * stableProjection 𝓜 x=stableProjection 𝓜 x * a := (((StarSubalgebra.mem_centralizer_iff ℂ).mp ha.2 (stableProjection 𝓜 x) (Set.mem_singleton _)).1).symm
  rw [d.expect_apply ht,mul_apply_eq_comp,mul_apply_eq_comp a,d.expect_apply hb,
    ← mul_apply_eq_comp a (stableProjection 𝓜 x),hh,mul_apply_eq_comp]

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

theorem StandardModular.expect_right (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) (hb : b ∈ 𝓑) :
    d.expect (a*b)=d.expect a*b := by
  have ht := d.expect_left (star_mem hb) (star_mem ha)
  rw [← star_mul,d.expect_star ((𝓜).mul_mem ha hb.1),d.expect_star ha,← star_mul] at ht
  exact star_injective ht

theorem StandardModular.expect_weight (d : StandardModular 𝓜 x) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (T : ι → H →L[ℂ] H) (hm : ∀ i, T i ∈ 𝓜) :
    d.expect (∑ i, w i • T i) = ∑ i, w i • d.expect (T i) := by
  have ht : (∑ i, w i • T i) ∈ 𝓜 := (𝓜).sum_mem fun i _ => by
    rw [← Complex.coe_smul]
    exact (𝓜).smul_mem (hm i) _
  have hb : (∑ i, w i • d.expect (T i)) ∈ 𝓜 := (𝓜).sum_mem fun i _ => by
    rw [← Complex.coe_smul]
    exact (𝓜).smul_mem (d.expect_mem (hm i)).1 _
  apply d.codense.separate (d.expect_mem ht).1 hb
  rw [d.expect_apply ht,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,smul_apply,d.expect_apply (hm i),← Complex.coe_smul,_root_.map_smul,
    Complex.coe_smul]

theorem StandardModular.expect_both (d : StandardModular 𝓜 x)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓜) (hu : u ∈ 𝓑) :
    d.expect (a*b*u)=a*d.expect b*u := by
  rw [d.expect_right ((𝓜).mul_mem ha.1 hb) hu,d.expect_left ha hb]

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

theorem StandardModular.expect_mix_control (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    RadMixLimit 𝓜 x a (d.expect a) ∧ ‖d.expect a‖ ≤ ‖a‖ := by
  obtain ⟨f,hf,ht⟩ := mix_sequence ha x
  rw [← d.expect_apply ha] at ht
  have hm (n : ℕ) := ((hf n).control ha).1
  have hn (n : ℕ) := ((hf n).control ha).2
  have hb := (d.expect_mem ha).1
  refine ⟨?_,mix_norm d.codense hb hm hn ht⟩
  intro ε hε F
  have hs (y : H) : ∀ᶠ n in atTop, ‖f n y - d.expect a y‖ < ε := by
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp (mix_strong d.codense hb hm hn ht y) ε hε
  have hu := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn',hs'⟩ := (hu.and ((eventually_all_finset F).mpr fun y _ => hs y)).exists
  obtain ⟨K,hK,u,w,hu,hw,h₁,h₂,hf'⟩ := hf n
  refine ⟨K,hK,u,w,hu,hw,h₁,fun i => (h₂ i).trans hn',fun y hy => ?_⟩
  rw [hf']
  exact (hs' y hy).le

theorem StandardModular.expect_mix (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    RadMixLimit 𝓜 x a (d.expect a) := (d.expect_mix_control ha).1

theorem StandardModular.expect_bound (d : StandardModular 𝓜 x) (ha : a ∈ 𝓜) :
    ‖d.expect a‖ ≤ ‖a‖ := (d.expect_mix_control ha).2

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

theorem BetaSource.exclude (h : BetaSource d e) (hp : AzPacketLower d)
    (hn : FreqNonabelian 𝓑 e)
    (ht : ∀ t : ℝ, ∀ a ∈ 𝓑, h.act t a=a) : e=0 := by
  by_contra he
  obtain ⟨a,ha,hea,b,hb,hne⟩ := hn e h.central.freq_proj h.central.idem he
  have hi (t : ℝ) (c : H →L[ℂ] H) (hc : c ∈ 𝓑) :
      FreqLink 𝓑 d.j x e (Real.exp t) c c := by
    have hl := h.link t hc
    rwa [ht _ _ hc] at hl
  exact hne (d.rad_packet_commute h.unit hp h.central
    (d.radCentral_flow h.unit h.central.toRadCentral) d.expect
    (fun _ hT => d.expect_mix hT) (fun _ _ c T hT => d.expect_weight c T hT)
    (fun _ hT => d.expect_mem hT)
    (fun _ hf _ hT => d.expect_both hf hT (star_mem hf))
    (fun _ hT => d.expect_bound hT) hi h.normal a ha hea b hb)

end PureSW
end
