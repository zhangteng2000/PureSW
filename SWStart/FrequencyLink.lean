import SWStart.CentralAverage
import SWStart.NormalDef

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

def ModConj.right (j : ModConj H) (a : H →L[ℂ] H) := j.mirror (star a)

theorem ModConj.right_star (j : ModConj H) (a : H →L[ℂ] H) :
    star (j.right a) = j.right (star a) := j.star_mirror _

theorem ModConj.right_mul (j : ModConj H) (a b : H →L[ℂ] H) :
    j.right (a*b) = j.right b * j.right a := by
  unfold ModConj.right
  rw [star_mul,j.mul]

theorem ModConj.right_norm (j : ModConj H) (a : H →L[ℂ] H) :
    ‖j.right a‖ = ‖a‖ := by rw [ModConj.right,j.mirror_norm,norm_star]

theorem StandardModular.right_mem (d : StandardModular R x) (ha : a ∈ R) :
    d.j.right a ∈ commutantAlgebra R := d.mirror_left _ (star_mem ha)

theorem StandardModular.right_unit (d : StandardModular R x) (a : H →L[ℂ] H) :
    d.j.right a x = d.j.J (star a x) := by
  rw [ModConj.right,d.j.apply,d.fixed]

theorem StandardModular.freq_product (d : StandardModular R x)
    (ha : a ∈ R) (hb : b ∈ R) (r s : ℝ) :
    radFreq d.j (r*s) x (a*b) =
      a (radFreq d.j s x b) + s • d.j.right b (radFreq d.j r x a) := by
  unfold radFreq
  rw [← d.right_unit,← d.right_unit,← d.right_unit,d.j.right_mul,
    mul_apply_eq_comp,mul_apply_eq_comp,map_sub,map_sub,← Complex.coe_smul s,
    ← Complex.coe_smul r,← Complex.coe_smul (r*s),map_smul,map_smul,smul_sub,
    ← mul_apply_eq_comp a (d.j.right b),← (commutant_iff.mp (d.right_mem hb) _ ha).eq,
    mul_apply_eq_comp,Complex.ofReal_mul,mul_comm (r:ℂ),mul_smul]
  simp only [← Complex.coe_smul]
  abel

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

theorem StandardModular.freq_star (d : StandardModular R x) (a : H →L[ℂ] H) :
    ‖(star a - star (d.j.right a)) x‖ = ‖radFreq d.j 1 x a‖ := by
  rw [sub_apply,d.j.right_star,d.right_unit,star_star,← d.j.norm (star a x - _),map_sub,
    d.j.invol,norm_sub_rev,radFreq,one_smul]

theorem StandardModular.freq_paired
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ StarSubalgebra.centralizer ℂ S, ‖a‖ ≤ K →
      ‖radFreq d.j 1 x a‖ < δ → ‖(a - d.j.right a) z‖ < ε := by
  obtain ⟨t,ht,he⟩ := hz.paired_columns hx (K*K) (sq_pos_of_pos hε)
  let δ := min (t/4) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  refine ⟨δ,hδ,?_⟩
  intro a ha hn hf
  let b := d.j.right a
  have h (c : H →L[ℂ] H) (hc : ‖c‖ ≤ K) : ‖star c*c‖ ≤ K*K ∧ ‖c*star c‖ ≤ K*K := by
    constructor
    · apply (norm_mul_le _ _).trans
      rw [norm_star]
      exact mul_self_le_mul_self (norm_nonneg _) hc
    · apply (norm_mul_le _ _).trans
      rw [norm_star]
      exact mul_self_le_mul_self (norm_nonneg _) hc
  have hb : ‖b‖ ≤ K := (d.j.right_norm a).trans_le hn
  have h₀ : ‖(a-b) x‖ = ‖radFreq d.j 1 x a‖ := by
    unfold b radFreq
    rw [sub_apply,d.right_unit,one_smul]
  have hh := he Unit (fun _ => a) (fun _ => b) (fun _ => ha)
    (fun _ => d.right_mem ha) (by simpa using (h _ hn).1) (by simpa using (h _ hn).2)
    (by simpa using (h _ hb).1) (by simpa using (h _ hb).2) (by
      simp only [Fintype.sum_unique,h₀,show ‖(star a - star b) x‖ = ‖radFreq d.j 1 x a‖ from
        d.freq_star a]
      nlinarith [hf.trans_le (min_le_left _ _),hf.trans_le (min_le_right _ _),
        norm_nonneg (radFreq d.j 1 x a)])
  simp only [Fintype.sum_unique] at hh
  change ‖(a-b) z‖ < ε
  nlinarith [sq_nonneg ‖(star a-star b) z‖]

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

theorem StandardModular.freq_small
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ StarSubalgebra.centralizer ℂ S, ‖T‖ ≤ K →
      ‖radFreq d.j 1 x T‖ < δ → ‖(a*T-T*a) x‖ < ε := by
  obtain ⟨δ,hδ,he⟩ := d.freq_paired hx (stableAlgebra_vec d.codense ha) (half_pos hε) K
  have hp : 0 < ‖a‖+1 := by positivity
  refine ⟨min δ (ε/2/(‖a‖+1)),lt_min hδ (by positivity),?_⟩
  intro T hT hn hf
  have h₁ := he T hT hn (hf.trans_le (min_le_left _ _))
  have h₂ : ‖a (radFreq d.j 1 x T)‖ < ε/2 := by
    have h := (lt_div_iff₀ hp).mp (hf.trans_le (min_le_right _ _))
    apply (a.le_opNorm _).trans_lt
    nlinarith [norm_nonneg (radFreq d.j 1 x T)]
  have hc := (commutant_iff.mp (d.right_mem hT) _ ha.1).eq
  have h : (a*T-T*a) x = a (radFreq d.j 1 x T) - (T-d.j.right T) (a x) := by
    rw [radFreq,one_smul,← d.right_unit,sub_apply,sub_apply,map_sub,
      ← mul_apply_eq_comp (d.j.right T),hc,mul_apply_eq_comp a (d.j.right T),
      mul_apply_eq_comp,mul_apply_eq_comp]
    abel
  rw [h]
  apply (norm_sub_le _ _).trans_lt
  linarith only [h₁,h₂]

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

def FreqLink (R : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H) (x : H)
    (e : H →L[ℂ] H) (r : ℝ) (a b : H →L[ℂ] H) : Prop :=
  ∀ (K ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ T ∈ R, e*T=T → ‖T‖ ≤ K → ‖radFreq j r x T‖ < δ → ‖(a*T-T*b) x‖ < ε

theorem StandardModular.link_one
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (e : H →L[ℂ] H) : FreqLink (stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
      d.j x e 1 a a := by
  intro K ε hε
  obtain ⟨δ,hδ,he⟩ := d.freq_small hx ha hε K
  exact ⟨δ,hδ,fun _ hT _ => he _ hT.1⟩

variable {j : ModConj H} {f : ℕ → H →L[ℂ] H}

theorem FreqLink.on_sequence (h : FreqLink R j x e r a b)
    (hf : RadNormal R j x e r K f) :
    Tendsto (fun n => (a*f n-f n*b) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h K ε hε
  filter_upwards [hf.freq.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_zero_right]
  exact he _ (hf.mem n) (hf.support n) (hf.bound n) hn

theorem StandardModular.freq_bound (d : StandardModular R x)
    (ha : a ∈ R) (hb : b ∈ R) (r s : ℝ) :
    ‖radFreq d.j (r*s) x (a*b)‖ ≤
      ‖a‖ * ‖radFreq d.j s x b‖ + |s| * (‖b‖ * ‖radFreq d.j r x a‖) := by
  rw [d.freq_product ha hb]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply add_le_add (a.le_opNorm _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact ((d.j.right b).le_opNorm _).trans_eq (by rw [d.j.right_norm])

theorem StandardModular.freq_inverse (d : StandardModular R x)
    (a : H →L[ℂ] H) (hr : r ≠ 0) :
    radFreq d.j r⁻¹ x (star a) = - (r⁻¹ • d.j.J (radFreq d.j r x a)) := by
  rw [radFreq,radFreq,star_star,map_sub,map_smul,d.j.invol,smul_sub,inv_smul_smul₀ hr,neg_sub]

end PureSW
end
