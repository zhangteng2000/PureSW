import SWStart.BetaCover
import SWStart.BetaBand
import SWStart.FreqNarrow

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

theorem BetaSource.narrow (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hn : a ≠ 0) (hh : h.band p q a) {δ : ℝ} (hδ : 0<δ) :
    ∃ r ∈ Metric.closedBall p q,
      h.filter (azFlat r (δ/2) δ (half_pos hδ).le (half_lt_self hδ)) ha ≠ 0 := by
  classical
  let I := Metric.closedBall p q
  let G (i : I) := azFlat i.val (δ/2) δ (half_pos hδ).le (half_lt_self hδ)
  by_contra! hne
  have hg (i : I) : h.filter (G i) ha=0 := hne _ i.property
  let V (i : I) := Metric.ball i.val (δ/2)
  have hc : I ⊆ ⋃ i : I, V i := fun r hr =>
    mem_iUnion.mpr ⟨⟨r,hr⟩,Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨F,hF⟩ := (isCompact_closedBall p q).elim_finite_subcover V
    (fun _ => Metric.isOpen_ball) hc
  have he (w : ℝ → H) (hw : Integrable w) : (∫ t, h.act t a (w t))=0 := by
    obtain ⟨v,hv,hz,ht⟩ := h.erase_cover ha G hg F hw
    rw [ht]
    apply hh.2.1 _ hv
    intro s hs
    obtain ⟨i,hii⟩ := mem_iUnion.mp (hF hs)
    obtain ⟨hi,hv⟩ := mem_iUnion.mp hii
    exact hz _ (Or.inr ⟨i,hi,azFlatOne i.val (half_pos hδ).le (half_lt_self hδ) s (ball_subset_closedBall hv)⟩)
  have h₀ (t : ℝ) : h.act t 0=0 := h.central_fix t (𝓑).zero_mem (fun _ _ => Commute.zero_left _)
  have ht : h.act 0 a=h.act 0 0 := by
    apply beta_action_ext (h.family ha) (h.family (𝓑).zero_mem)
    intro w hw
    change (∫ t, h.act t a (w t))=∫ t, h.act t 0 (w t)
    simp only [he w hw,h₀,zero_apply,integral_zero]
  rw [h.at_zero ha,h₀] at ht
  exact hn ht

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

theorem BetaSource.second (h : BetaSource d e) : FreqSecond d e h.band := by
  refine ⟨fun ha _ hf hh => hh.cut ha hf,
    fun _ _ hh => hh.star,fun ha _ hb _ h₁ h₂ => h₁.mul h₂ ha hb,
    fun ha _ hh r => hh.spin ha r,fun ha _ hh k => hh.filter ha k,?_⟩
  intro a₀ z₀ s₀ r₀ t₀ u₀ hz₀ he₀ ha₀ hz' hne₀ hr₀ hu₀ hb₀ hh₀
  refine freq_second_point (d:=d) (Q:=h.band) h.unit ?_ ?_ ?_
    hz₀ he₀ ha₀ hz' hne₀ hr₀ hu₀ hb₀ hh₀
  · exact fun _ _ _ _ hi hh => hh.mono hi
  · exact fun ha _ hh k => hh.filter ha k
  intro a z s r t u hz _ ha hza hne hr _ hm hh δ hδ
  obtain ⟨w,hw,hw'⟩ := h.narrow ha hne hh hδ
  let G := azFlat w (δ/2) δ (half_pos hδ).le (half_lt_self hδ)
  rw [Metric.mem_closedBall,Real.dist_eq] at hw
  exact ⟨w,hw,_,h.filter_mem G ha,h.filter_support G ha hz.mem
      (commutant_iff.mp hz.com) hza,hw',
    h.filter_spin_band ha hm hr G,
    h.filter_band G ha hδ.le (azFlatZero w (half_pos hδ).le (half_lt_self hδ))⟩

end PureSW
end
