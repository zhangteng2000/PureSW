import SWStart.BetaFix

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

theorem BetaSource.filter_spin_band (h : BetaSource d e)
    (ha : a ∈ 𝓑) (hm : AzBand d.m (Metric.closedBall p q) (a x)) (hq : 0≤q) (k : AzTransfer) :
    AzBand d.m (Metric.closedBall p q) (h.filter k ha x) := by

  have hs (t : ℝ) : AzBand d.m (Metric.closedBall p q) (h.act t a x) := by
    apply azBandTight d.m hq
    intro δ hδ
    have hd : q < q+δ := lt_add_of_pos_right _ hδ
    let g := azFlat p q _ hq hd
    have he : azFilter d.freq_system g (h.act t a) = h.act t a := by
      rw [← h.act_azFilter _ ha,azFilterFix d.freq_system g ha hm (azFlatOne p hq hd)]
    rw [← he]
    exact azFilterBand d.freq_system g _ (azFlatZero p hq hd)
  intro l hl
  rw [h.filter_apply,← (d.m.ev l).integral_comp_comm (h.filter_int k ha x)]
  simp only [_root_.map_smul,fun t => hs t l hl,smul_zero,integral_zero]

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

theorem BetaSource.erase_cover (h : BetaSource d e) (ha : a ∈ 𝓑)
    {ι : Type*} (g : ι → AzTransfer) (hg : ∀ i, h.filter (g i) ha=0)
    (F : Finset ι) (hw : Integrable W) :
    ∃ V : ℝ → H, Integrable V ∧
      (∀ s, ((∫ t, azChar s t • W t) = 0 ∨ ∃ i ∈ F, (g i).f s=1) →
        (∫ t, azChar s t • V t) = 0) ∧
      (∫ t, h.act t a (W t)) = ∫ t, h.act t a (V t) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨W,hw,fun s hs => ?_,rfl⟩
    simpa using hs
  | @insert i F _ ih =>
    obtain ⟨V,hv,hz,he⟩ := ih
    have hi := beta_conv_int (g i) hv
    refine ⟨V-betaConv (g i) V,hv.sub hi,fun s hs => ?_,?_⟩
    · simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub (beta_char_int s hv) (beta_char_int s hi),beta_conv_char _ _ hv]
      by_cases h₁ : (g i).f s=1
      · rw [h₁,one_smul,sub_self]
      have h₂ : (∫ t, azChar s t • V t)=0 := by
        apply hz
        rcases hs with h₀|⟨j,hj,ht⟩
        · exact Or.inl h₀
        rcases Finset.mem_insert.mp hj with rfl|hf
        · exact (h₁ ht).elim
        exact Or.inr ⟨j,hf,ht⟩
      rw [h₂,smul_zero,sub_zero]
    have h₁ : Integrable (fun t => h.act t a (V t)) := (h.family ha).int_self hv
    have h₂ : Integrable (fun t => h.act t a (betaConv (g i) V t)) := (h.family ha).int_self hi
    simp only [Pi.sub_apply,map_sub]
    rw [integral_sub h₁ h₂,← h.filter_conv _ ha hv,hg i]
    have hz' (t : ℝ) : h.act t 0=0 := h.central_fix t (𝓑).zero_mem (fun _ _ => Commute.zero_left _)
    simp only [hz',zero_apply,integral_zero,sub_zero,he]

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

theorem BetaSource.zero_cover (h : BetaSource d e) (ha : a ∈ 𝓑)
    (I : Set ℝ) (hi : IsCompact I)
    (hg : ∀ r ∈ I, ∃ k : AzTransfer, h.filter k ha=0 ∧ ∀ᶠ s in 𝓝 r, k.f s=1)
    (hw : Integrable W) (hz : ∀ s ∉ I, (∫ t, azChar s t • W t)=0) :
    (∫ t, h.act t a (W t))=0 := by
  classical
  have hl (u : I) := hg u.val u.property
  choose G hG hK using hl
  let V (u : I) := interior {s | (G u).f s=1}
  have hv : I ⊆ ⋃ i : I, V i := by
    intro r hr
    apply mem_iUnion.mpr
    exact ⟨⟨r,hr⟩,mem_interior_iff_mem_nhds.mpr (hK ⟨r,hr⟩)⟩
  obtain ⟨F,hF⟩ := hi.elim_finite_subcover V (fun _ => isOpen_interior) hv
  obtain ⟨w,hw',hz',he⟩ := h.erase_cover ha G hG F hw
  rw [he]
  apply beta_fourier_zero (h.family ha) hw'
  intro s
  apply hz'
  by_cases hs : s ∈ I
  · obtain ⟨i,hf⟩ := mem_iUnion.mp (hF hs)
    obtain ⟨hif,hv⟩ := mem_iUnion.mp hf
    exact Or.inr ⟨i,hif,@interior_subset ℝ _ {t | (G i).f t=1} s hv⟩
  exact Or.inl (hz _ hs)

end PureSW
end
