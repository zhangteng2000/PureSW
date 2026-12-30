import SWStart.LimitLink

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

theorem FreqLink.strong (h : FreqLink B j x e r a b)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (ha : a ∈ R) (hb : b ∈ R) (hf : RadNormal B j x e r K f) (y : H) :
    Tendsto (fun n => (a*f n-f n*b) y) atTop (𝓝 0) := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hf.bound 0)
  let T (n : ℕ) := a*f n-f n*b
  apply DenseRange.induction_on hc (p := fun z => Tendsto (fun n => T n z)
    atTop (𝓝 0)) y
  · apply strong_zero_closed (C := ‖a‖*K+K*‖b‖+1) (by positivity)
    filter_upwards with n
    intro z
    apply ((T n).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    apply le_add_of_le_of_nonneg _ zero_le_one
    apply add_le_add
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hf.bound n) (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hf.bound n) (norm_nonneg _))
  intro c
  have ht := (c.val.continuous.tendsto 0).comp (h.on_sequence hf)
  rw [map_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have hmem : T n ∈ R := R.sub_mem (R.mul_mem ha (hB (hf.mem n))) (R.mul_mem (hB (hf.mem n)) hb)
  exact DFunLike.congr_fun (commutant_iff.mp c.property _ hmem).eq x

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

omit [CompleteSpace H] in
theorem tendsto_clm_zero {ι : Type*} {l : Filter ι} {u : ι → H →L[ℂ] H}
    {v : ι → H} (hu : ∀ᶠ i in l, ‖u i‖ ≤ K) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => u i (v i)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hv.norm.const_mul K
  rw [norm_zero,mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [hu] with i hi
  exact ((u i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

omit [CompleteSpace H] in
theorem rad_wot_unique {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → H →L[ℂ] H}
    (ha : RadWOT l T a) (hb : RadWOT l T b) : a=b := by
  ext y
  apply ext_inner_left ℂ
  intro z
  exact tendsto_nhds_unique (ha y z) (hb y z)

theorem rad_support {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H}
    (h : RadWOT l T b) (a : H →L[ℂ] H) :
    RadWOT l (fun n => a*T n) (a*b) := by
  intro y z
  simpa only [mul_apply_eq_comp,adj_pair,star_star] using h y (star a z)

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

theorem FreqLink.sandwich (h : FreqLink B j x e r a b)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (ha : a ∈ R) (hb : b ∈ R) (he : e*b=b) (hf : RadNormal B j x e r K f) :
    RadWOT atTop (fun n => star (f n)*a*f n) b := by
  intro y z
  have h' : ∀ᶠ n in (atTop : Filter ℕ), ‖star (f n)‖ ≤ K :=
    Eventually.of_forall fun n => by rw [norm_star]; exact hf.bound n
  have hd := tendsto_clm_zero h' (h.strong hc hB ha hb hf y)
  have ht := ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hd).add (hf.col (b y) z)
  have hh : e (b y) = b y := by rw [← mul_apply_eq_comp,he]
  simpa only [hh,inner_zero_right,zero_add,sub_apply,mul_apply_eq_comp,map_sub,
    inner_sub_right,sub_add_cancel] using ht

theorem FreqLink.unique (h : FreqLink B j x e r a b) (h' : FreqLink B j x e r a v)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (ha : a ∈ R) (hb : b ∈ R) (hv : v ∈ R) (he : e*b=b) (he' : e*v=v)
    (hf : RadNormal B j x e r K f) : b=v :=
  rad_wot_unique (h.sandwich hc hB ha hb he hf) (h'.sandwich hc hB ha hv he' hf)

end PureSW
end
