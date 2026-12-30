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
variable (h : BetaSource d e)

theorem freq_dist (j : ModConj H) (hx : ‖x‖=1) (ha : ‖a‖ ≤ K) (r s : ℝ) :
    ‖radFreq j r x a‖ ≤ ‖radFreq j s x a‖ + |s-r| * K := by
  have h : radFreq j r x a = radFreq j s x a + (s-r) • j.J (star a x) := by
    rw [radFreq,radFreq,sub_smul]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul,j.norm,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact ((star a).le_opNorm x).trans (by rw [norm_star,hx,mul_one]; exact ha)

theorem BetaSource.corner_sub (h : BetaSource d e) (t p : ℝ) (ha : a ∈ 𝓑) :
    e (h.act t a x - h.act p a x) = h.act t a x - h.act p a x := by
  have h' := (h.outside t ha).trans (h.outside p ha).symm
  rw [sub_mul,sub_mul,one_mul,one_mul] at h'
  have hh := DFunLike.congr_fun h' x
  rw [sub_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp] at hh
  rw [map_sub]
  rw [← sub_eq_zero]
  calc
    _ = (h.act p a x - e (h.act p a x)) - (h.act t a x - e (h.act t a x)) := by abel
    _ = _ := by rw [hh,sub_self]

theorem BetaSource.near_bound (h : BetaSource d e)
    (ha : a ∈ 𝓑) (hf : RadNormal 𝓑 d.j x e (Real.exp t) K f)
    (hs : ∀ᶠ n in atTop, ‖(a*f n-f n*h.act p a) x‖ ≤ L) :
    ‖h.act t a x - h.act p a x‖ ≤ L := by
  have hu := (hf.column_energy h.central (h.act t a x-h.act p a x)).sqrt
  simp only [h.corner_sub t p ha,Real.sqrt_sq (norm_nonneg _)] at hu
  have hv := ((h.link t ha).on_sequence hf).norm.add_const L
  rw [norm_zero,zero_add] at hv
  apply le_of_tendsto_of_tendsto hu hv
  filter_upwards [hs] with n hn
  have hm : f n (h.act t a x-h.act p a x) =
      (a*f n-f n*h.act p a) x - (a*f n-f n*h.act t a) x := by
    simp only [sub_apply,mul_apply_eq_comp,map_sub]
    abel
  rw [hm]
  exact (norm_sub_le _ _).trans ((add_le_add hn le_rfl).trans_eq (add_comm _ _))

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

theorem BetaSource.cont_unit (h : BetaSource d e) (ha : a ∈ 𝓑) :
    Continuous (fun t => h.act t a x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K,hK⟩ := h.supply (p-1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := h.link p ha K (ε/2) (half_pos hε)
  have hc : Continuous (fun t => |Real.exp t - Real.exp p| * K) := by fun_prop
  have h₀ : |Real.exp p - Real.exp p| * K < δ/2 := by simpa using half_pos hδ
  filter_upwards [lt_mem_nhds (show p-1 < p by linarith),
    (hc.tendsto p).eventually (gt_mem_nhds h₀)] with t ht hdist
  obtain ⟨f,hf⟩ := hK t ht.le
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply h.near_bound ha hf
  filter_upwards [hf.freq.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  apply le_of_lt
  apply hl _ (hf.mem n) (hf.support n) (hf.bound n)
  apply (freq_dist _ h.unit (hf.bound n) _ (Real.exp t)).trans_lt
  exact (add_lt_add hn hdist).trans_eq (add_halves δ)

end PureSW
end
