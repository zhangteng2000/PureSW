import SWStart.FreqJointFilter

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
def FreqLattice (s t : ℝ) : Prop := ∃ n : ℤ, s*t = (n : ℝ)*Real.pi

theorem FreqLattice.rigid (h : FreqLattice s t) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ v w : ℝ, |v-s| ≤ 6*ρ → |w-t| ≤ 6*ρ →
      FreqLattice v w → v*w=s*t := by
  have hc : Continuous (fun q : ℝ × ℝ => q.1*q.2) := by fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (s,t)))
    Real.pi Real.pi_pos
  refine ⟨δ/7,by positivity,?_⟩
  rintro v w hv hw ⟨m,hm⟩
  obtain ⟨n,hn⟩ := h
  have hd : dist (v,w) (s,t) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    change dist v s<δ ∧ dist w t<δ
    rw [Real.dist_eq,Real.dist_eq]
    constructor <;> linarith
  have hh : dist (v*w) (s*t) < Real.pi := hδ' hd
  rw [Real.dist_eq,hm,hn,← sub_mul,abs_mul,abs_of_pos Real.pi_pos] at hh
  have he : |(m:ℝ)-(n:ℝ)| < 1 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp
    (by simpa only [one_mul] using hh)
  have he' : |m-n| < (1:ℤ) := by exact_mod_cast he
  have he'' : m=n := by rw [abs_lt] at he'; omega
  rw [hm,hn,he'']

theorem freq_rectangles (h : FreqLattice s t) (hs : s≠0) (ht : t≠0) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ < |s| ∧ ρ < |t| ∧
      (∀ v w : ℝ, |v| ≤ 3*ρ → |w| ≤ 3*ρ → FreqLattice v w → v*w=0) ∧
      ∀ v w : ℝ, |v-s| ≤ 6*ρ → |w-t| ≤ 6*ρ → FreqLattice v w → v*w=s*t := by
  have hz : FreqLattice 0 0 := ⟨0,by simp⟩
  obtain ⟨a,ha,ha'⟩ := hz.rigid
  obtain ⟨b,hb,hb'⟩ := h.rigid
  let ρ := min (min a b) (min (|s|/2) (|t|/2))
  have hρ : 0<ρ := lt_min (lt_min ha hb)
    (lt_min (half_pos (abs_pos.mpr hs)) (half_pos (abs_pos.mpr ht)))
  have h₁ : ρ ≤ a ∧ ρ ≤ b := le_min_iff.mp (min_le_left _ _)
  have h₂ : ρ ≤ |s|/2 ∧ ρ ≤ |t|/2 := le_min_iff.mp (min_le_right _ _)
  refine ⟨ρ,hρ,by linarith,by linarith,?_,?_⟩
  · intro v w hv hw hh
    rw [ha' v w (by rw [sub_zero];linarith) (by rw [sub_zero];linarith) hh,zero_mul]
  · intro v w hv hw hh
    exact hb' v w (by linarith) (by linarith) hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
/-- A translation along the first coordinate cannot preserve the same nonzero
product on a fixed small rectangle, even with an arbitrarily small error. -/
theorem freq_horizontal_gap {ρ : ℝ} (hρ : 0<ρ) (ht : ρ < |t|) (hq : r≠0) (s : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤ρ ∧ ∀ v w v' w' : ℝ,
      |v-s| ≤ ρ → |w-t| ≤ ρ → |v'-(v+r)| ≤ δ+δ → |w'-w| ≤ δ+δ →
      |v'-s| ≤ 6*ρ → v'*w' ≠ v*w := by
  let D := |t|+|s|+7*ρ
  let A := |r| * (|t|-ρ)
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := mul_pos (abs_pos.mpr hq) (sub_pos.mpr ht)
  let δ := min ρ (A/(4*D))
  have hδ : 0<δ := lt_min hρ (by positivity)
  have hδ' : δ*(4*D) ≤ A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro v w v' w' _ hw hu hu' hv he
  have hl : |t|-ρ ≤ |w| := by
    have hh := abs_sub_abs_le_abs_sub t w
    rw [abs_sub_comm t w] at hh
    linarith
  have hb : |w| ≤ |t|+ρ := by linarith [abs_sub_abs_le_abs_sub w t]
  have hc : |v'| ≤ |s|+6*ρ := by linarith [abs_sub_abs_le_abs_sub v' s]
  have eq : r*w = v'*(w-w') - (v'-(v+r))*w := by
    linear_combination he
  have hn : A ≤ (δ+δ)*D := by
    calc A ≤ |r| * |w| := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
         _ = |v'*(w-w') - (v'-(v+r))*w| := by rw [← abs_mul,eq]
         _ ≤ |v'*(w-w')| + |(v'-(v+r))*w| := abs_sub _ _
         _ ≤ (|s|+6*ρ)*(δ+δ)+(δ+δ)*(|t|+ρ) := by
           rw [abs_mul,abs_mul,abs_sub_comm w w']
           exact add_le_add (mul_le_mul hc hu' (abs_nonneg _) (by positivity))
             (mul_le_mul hu hb (abs_nonneg _) (by positivity))
         _ = (δ+δ)*D := by unfold D; ring
  linarith

end PureSW
end
