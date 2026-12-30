import SWStart.FrequencyLink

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

theorem alongNat_le : alongNat ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _

theorem bounded_rad_wot (f : ℕ → H →L[ℂ] H) (K : ℝ) (hn : ∀ n, ‖f n‖ ≤ K) :
    ∃ b : H →L[ℂ] H, RadWOT alongNat f b := by
  let c : ℂ := (K+1:ℝ)
  have hk : 0 ≤ K := (norm_nonneg _).trans (hn 0)
  have hp : 0 < K+1 := by positivity
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h (n : ℕ) : ‖c⁻¹ • f n‖ ≤ 1 := by
    rw [norm_smul,norm_inv,show ‖c‖ = K+1 by
      unfold c; rw [Complex.norm_real,Real.norm_of_nonneg hp.le],inv_mul_le_iff₀ hp]
    linarith [hn n]
  obtain ⟨b,_,he⟩ := contraction_wot h
  refine ⟨c • b,fun y z => ?_⟩
  have ht := (he z y).const_mul c
  simpa only [smul_apply,inner_smul_right,← mul_assoc,mul_inv_cancel₀ hc,one_mul] using ht

theorem sandwich_limit
    (hf : ∀ n, f n ∈ StarSubalgebra.centralizer ℂ S)
    (hn : ∀ n, ‖f n‖ ≤ K)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) :
    ∃ b ∈ StarSubalgebra.centralizer ℂ S, RadWOT alongNat (fun n => star (f n)*a*f n) b := by
  let R := StarSubalgebra.centralizer ℂ S
  have hk : 0 ≤ K := (norm_nonneg _).trans (hn 0)
  have h (n : ℕ) : ‖star (f n)*a*f n‖ ≤ K*‖a‖*K := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hn n) (norm_nonneg _) (by positivity))
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _)
  obtain ⟨b,hb⟩ := bounded_rad_wot _ _ h
  exact ⟨b,wot_centralizer (fun n => R.mul_mem (R.mul_mem (show star (f n) ∈ R from star_mem (hf n)) ha) (hf n))
    (fun y z => hb z y),hb⟩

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

omit [CompleteSpace H] in
theorem weak_vec_bound {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → H}
    (h : ∀ z, Tendsto (fun n => ⟪z,v n⟫_ℂ) l (𝓝 ⟪z,y⟫_ℂ))
    (hn : ∀ᶠ n in l, ‖v n‖ ≤ K) : ‖y‖ ≤ K := by
  by_cases hy : y = 0
  · obtain ⟨n,hn'⟩ := hn.exists
    rw [hy,norm_zero]
    exact (norm_nonneg _).trans hn'
  have he : ‖⟪y,y⟫_ℂ‖ ≤ ‖y‖ * K := by
    apply le_of_tendsto (h y).norm
    filter_upwards [hn] with n h₀
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    sq] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hy)

theorem link_limit {a b : H →L[ℂ] H}
    (h₁ : RadWOT alongNat (fun n => star (f n)*a*f n) b)
    (h₂ : RadWOT atTop (fun n => star (f n)*f n) e)
    (he : e*v=v) (hb : ∀ᶠ n in alongNat, ‖star (f n) ((a*(f n*v)-(f n*v)*a) x)‖ ≤ K) :
    ‖(b*v-v*a) x‖ ≤ K := by
  apply weak_vec_bound _ hb
  intro z
  have ht := (h₁ (v x) z).sub ((h₂ (v (a x)) z).mono_left alongNat_le)
  rw [sub_apply,inner_sub_right,mul_apply_eq_comp,mul_apply_eq_comp]
  have h' : e (v (a x)) = v (a x) := by rw [← mul_apply_eq_comp,he]
  rw [h'] at ht
  simpa only [mul_apply_eq_comp,sub_apply,map_sub,inner_sub_right] using ht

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

theorem StandardModular.link_of_limit
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hf : RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r K f)
    (hl : RadWOT alongNat (fun n => star (f n)*a*f n) b)
    (hr : r*s=1) :
    FreqLink (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e s b a := by
  intro L ε hε
  have hk : 0 ≤ K := (norm_nonneg _).trans (hf.bound 0)
  have hp : 0 < K+1 := by positivity
  obtain ⟨δ,hδ,he⟩ := d.freq_small hx ha (show 0 < ε/2/(K+1) by positivity) (K*L)
  refine ⟨δ/2/(K+1),by positivity,?_⟩
  intro T hT het hnt hft
  have h₀ : K * ‖radFreq d.j s x T‖ < δ/2 := by
    have h := (lt_div_iff₀ hp).mp hft
    nlinarith only [h,norm_nonneg (radFreq d.j s x T)]
  have hh := ((hf.freq.const_mul ‖T‖).const_mul |s|).mono_left alongNat_le
  rw [mul_zero,mul_zero] at hh
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply link_limit hl hf.col het
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  have h₁ := mul_le_mul_of_nonneg_right (hf.bound n) (norm_nonneg (radFreq d.j s x T))
  have h₂ : ‖radFreq d.j 1 x (f n*T)‖ < δ := by
    have hi := d.freq_bound (hf.mem n).1 hT.1 r s
    rw [hr] at hi
    apply hi.trans_lt
    exact (add_lt_add (h₁.trans_lt h₀) hn).trans_eq (add_halves δ)
  have hm : ‖f n*T‖ ≤ K*L :=
    (norm_mul_le _ _).trans (mul_le_mul (hf.bound n) hnt (norm_nonneg _) hk)
  have h₃ := he _ ((StarSubalgebra.centralizer ℂ S).mul_mem (hf.mem n).1 hT.1) hm h₂
  apply ((star (f n)).le_opNorm _).trans
  rw [norm_star]
  apply (mul_le_mul_of_nonneg_right (hf.bound n) (norm_nonneg _)).trans
  have h₄ := (lt_div_iff₀ hp).mp h₃
  nlinarith only [h₄,norm_nonneg ((a*(f n*T)-(f n*T)*a) x)]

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
theorem link_product_limit {a b : H →L[ℂ] H}
    (h₁ : RadWOT alongNat (fun n => star (f n)*a*f n) b)
    (h₂ : RadWOT atTop (fun n => star (f n)*f n) e)
    (he : e*v=v) (hb : ∀ᶠ n in alongNat, ‖star (f n) ((a*(f n*v)-(f n*v)*u) x)‖ ≤ K) :
    ‖(b*v-v*u) x‖ ≤ K := by
  apply weak_vec_bound _ hb
  intro z
  have ht := (h₁ (v x) z).sub ((h₂ (v (u x)) z).mono_left alongNat_le)
  rw [sub_apply,inner_sub_right,mul_apply_eq_comp,mul_apply_eq_comp]
  have h' : e (v (u x)) = v (u x) := by rw [← mul_apply_eq_comp,he]
  rw [h'] at ht
  simpa only [mul_apply_eq_comp,sub_apply,map_sub,inner_sub_right] using ht

theorem StandardModular.link_product
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (h : FreqLink (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e (r*s) a u)
    (hf : RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r K f)
    (hl : RadWOT alongNat (fun n => star (f n)*a*f n) b) :
    FreqLink (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e s b u := by
  intro L ε hε
  have hk : 0 ≤ K := (norm_nonneg _).trans (hf.bound 0)
  have hp : 0 < K+1 := by positivity
  obtain ⟨δ,hδ,he⟩ := h (K*L) (ε/2/(K+1)) (by positivity)
  refine ⟨δ/2/(K+1),by positivity,?_⟩
  intro T hT het hnt hft
  have h₀ : K * ‖radFreq d.j s x T‖ < δ/2 := by
    have h := (lt_div_iff₀ hp).mp hft
    nlinarith only [h,norm_nonneg (radFreq d.j s x T)]
  have hh := ((hf.freq.const_mul ‖T‖).const_mul |s|).mono_left alongNat_le
  rw [mul_zero,mul_zero] at hh
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply link_product_limit hl hf.col het
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  have h₁ := mul_le_mul_of_nonneg_right (hf.bound n) (norm_nonneg (radFreq d.j s x T))
  have h₂ : ‖radFreq d.j (r*s) x (f n*T)‖ < δ := by
    have hi := d.freq_bound (hf.mem n).1 hT.1 r s
    apply hi.trans_lt
    exact (add_lt_add (h₁.trans_lt h₀) hn).trans_eq (add_halves δ)
  have hm : ‖f n*T‖ ≤ K*L :=
    (norm_mul_le _ _).trans (mul_le_mul (hf.bound n) hnt (norm_nonneg _) hk)
  have h₃ := he _ ((stableAlgebra _ _).mul_mem (hf.mem n) hT) (by rw [← mul_assoc,hf.support]) hm h₂
  apply ((star (f n)).le_opNorm _).trans
  rw [norm_star]
  apply (mul_le_mul_of_nonneg_right (hf.bound n) (norm_nonneg _)).trans
  have h₄ := (lt_div_iff₀ hp).mp h₃
  nlinarith only [h₄,norm_nonneg ((a*(f n*T)-(f n*T)*u) x)]

end PureSW
end
