import SWStart.BetaConv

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

theorem beta_action_ext (A B : AzFamily H)
    (h : ∀ w : ℝ → H, Integrable w → (∫ t, A.T t (w t)) = (∫ t, B.T t (w t))) :
    A.T 0 = B.T 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have he (r : ℝ) : Integrable (fun t => (azTri r (0-t):ℂ) • y) :=
    (ContinuousLinearMap.toSpanSingleton ℂ y).integrable_comp
      ((azTriInt r 0).ofReal (𝕜:=ℂ))
  have h₁ := beta_tri_limit (A.cont y) (fun t => A.norm t y) 0
  have h₂ := beta_tri_limit (B.cont y) (fun t => B.norm t y) 0
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards with r
  simpa only [_root_.map_smul] using (h _ (he r)).symm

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

theorem BetaSource.filter_fix (h : BetaSource d e) (k : AzTransfer)
    (ha : a ∈ 𝓑) (hh : BetaTest (fun t => h.act t a) p q)
    (hk : ∀ r ∈ Metric.closedBall p q, k.f r=1) : h.filter k ha=a := by
  have hm := h.filter_mem k ha
  have ht : ∀ w : ℝ → H, Integrable w →
      (∫ t, h.act t (h.filter k ha) (w t)) = ∫ t, h.act t a (w t) := by
    intro w hw
    rw [h.filter_conv _ ha hw]
    have hi := beta_conv_int k hw
    have hf (r : ℝ) (hr : r ∈ Metric.closedBall p q) :
        (∫ t, azChar r t • (betaConv k w t-w t)) = 0 := by
      simp only [smul_sub]
      rw [integral_sub (beta_char_int r hi) (beta_char_int r hw),beta_conv_char _ _ hw,
        hk r hr,one_smul,sub_self]
    have hz := hh _ (hi.sub hw) hf
    have h₁ : Integrable (fun t => h.act t a (betaConv k w t)) := (h.family ha).int_self hi
    have h₂ : Integrable (fun t => h.act t a (w t)) := (h.family ha).int_self hw
    simpa only [Pi.sub_apply,map_sub,integral_sub h₁ h₂,sub_eq_zero] using hz
  have hi : h.act 0 (h.filter k ha)=h.act 0 a :=
    beta_action_ext (h.family hm) (h.family ha) ht
  rwa [h.at_zero hm,h.at_zero ha] at hi

end PureSW
end
