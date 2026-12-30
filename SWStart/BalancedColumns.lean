import SWStart.Normalization
import SWStart.StrongLink

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem RadWOT.mirror {α : Type*} {l : Filter α} {f : α → H →L[ℂ] H}
    (h : RadWOT l f a) (j : ModConj H) :
    RadWOT l (fun n => j.mirror (f n)) (j.mirror a) := by
  intro y z
  simpa only [j.apply,j.swap' z,Complex.star_def,inner_conj_symm] using (h (j.J y) (j.J z)).star

omit [DecidableEq ι] in
theorem RadWOT.sum {α : Type*} {l : Filter α} {f : α → ι → H →L[ℂ] H}
    {A : ι → H →L[ℂ] H} (h : ∀ i, RadWOT l (fun n => f n i) (A i)) :
    RadWOT l (fun n => ∑ i, f n i) (∑ i, A i) := by
  intro y z
  simpa only [sum_apply,inner_sum] using tendsto_finsetSum Finset.univ (fun i _ => h i y z)

omit [DecidableEq ι] in
theorem rad_column_mirror (j : ModConj H) (f : ι → H →L[ℂ] H) :
    (∑ i, star (j.right (f i)) * j.right (f i)) = j.mirror (∑ i, f i * star (f i)) ∧
    (∑ i, j.right (f i) * star (j.right (f i))) = j.mirror (∑ i, star (f i) * f i) := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro y <;>
    simp only [ModConj.right,j.star_mirror,star_star,j.apply,sum_apply,
      mul_apply_eq_comp,map_sum,j.invol]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem StandardModular.rad_commutator_bound (d : StandardModular R x)
    (ha : a ∈ R) (hb : b ∈ R) :
    ‖(b*a-a*b) x‖^2 ≤ 2*(‖(b-d.j.right b) (a x)‖^2 +
      ‖a‖^2 * ‖radFreq d.j 1 x b‖^2) := by
  have he : (b*a-a*b) x = (b - d.j.right b) (a x) + -(a (radFreq d.j 1 x b)) := by
    rw [radFreq,one_smul,← d.right_unit,sub_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      map_sub,← mul_apply_eq_comp (d.j.right b),(commutant_iff.mp (d.right_mem hb) _ ha).eq,
      mul_apply_eq_comp]
    abel
  rw [he]
  refine (radTwo _ _).trans ?_
  rw [norm_neg,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) _)) (by norm_num)

omit [DecidableEq ι] in
theorem StandardModular.rad_commutator_sum (d : StandardModular R x)
    (ha : a ∈ R) {f : ι → H →L[ℂ] H} (hf : ∀ i, f i ∈ R) :
    (∑ i, ‖(f i*a-a*f i) x‖^2) ≤ 2*((∑ i, ‖(f i-d.j.right (f i)) (a x)‖^2) +
      ‖a‖^2 * (∑ i, ‖radFreq d.j 1 x (f i)‖^2)) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => d.rad_commutator_bound ha (hf i)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

universe uJ uF

/-- An estimate uniform in the number of entries and the indexing filter.
Only the weak limits of the row and column sums need to be bounded. -/
theorem StandardModular.rad_commutator_columns
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (C : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (α : Type uF) (l : Filter α)
      (f : α → J → H →L[ℂ] H),
      (∀ n i, f n i ∈ StarSubalgebra.centralizer ℂ S) →
      ∀ A D : H →L[ℂ] H, ‖A‖ ≤ C → ‖D‖ ≤ C →
        RadWOT l (fun n => ∑ i, star (f n i) * f n i) A →
        RadWOT l (fun n => ∑ i, f n i * star (f n i)) D →
        ∀ᶠ n in l, (∑ i, ‖radFreq d.j 1 x (f n i)‖^2) ≤ δ →
          (∑ i, ‖(f n i*a - a*f n i) x‖^2) < ε := by
  have hz := stableAlgebra_vec d.codense ha
  obtain ⟨t,ht,he⟩ := hz.weak_paired_columns hx C (show 0 < ε/8 by positivity)
  let δ := min (t/2) (ε/8/(‖a‖^2+1))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro J _ α l f hf A D hA hD hc hr
  have he' := he J α l f (fun n i => d.j.right (f n i)) hf
    (fun n i => d.right_mem (hf n i)) A D (d.j.mirror D) (d.j.mirror A)
    hA hD (by rw [d.j.mirror_norm];exact hD) (by rw [d.j.mirror_norm];exact hA) hc hr
    ((hr.mirror d.j).congr fun n => (rad_column_mirror d.j (f n)).1.symm)
    ((hc.mirror d.j).congr fun n => (rad_column_mirror d.j (f n)).2.symm)
  filter_upwards [he'] with n hn
  intro hs
  have hi : ∀ b, (b - d.j.right b) x = radFreq d.j 1 x b := by
    intro b
    rw [radFreq,one_smul,sub_apply,d.right_unit]
  have hm := hn (by
    simp only [hi,d.freq_star]
    linarith only [hs.trans (min_le_left _ _)])
  have hp : 0 ≤ ∑ i, ‖(star (f n i) - star (d.j.right (f n i))) (a x)‖^2 := by positivity
  have hq := (le_div_iff₀ (by positivity : 0 < ‖a‖^2+1)).mp (min_le_right (t/2) (ε/8/(‖a‖^2+1)))
  change δ * _ ≤ _ at hq
  refine (d.rad_commutator_sum ha.1 (hf n)).trans_lt ?_
  linarith only [hp,hm,hq,hd,hε,mul_le_mul_of_nonneg_left hs (sq_nonneg ‖a‖)]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem rad_balanced_limit {α : Type*} {l : Filter α} {u v : α → H} {a : H}
    (hv : Tendsto (fun n => ‖v n‖^2) l (𝓝 (‖a‖^2)))
    (h : Tendsto (fun n => u n - v n) l (𝓝 0)) :
    Tendsto (fun n => ‖u n‖^2) l (𝓝 (‖a‖^2)) := by
  have hm : Tendsto (fun n => ‖v n‖) l (𝓝 ‖a‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hv.sqrt
  have ht : Tendsto (fun n => ‖u n‖ - ‖v n‖) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n => ‖u n - v n‖) (fun n => norm_nonneg _) ?_ ?_
    · exact fun n => abs_norm_sub_norm_le (u n) (v n)
    · simpa only [norm_zero] using h.norm
  have hh : Tendsto (fun n => ‖u n‖) l (𝓝 ‖a‖) := by
    simpa only [sub_add_cancel,zero_add] using ht.add hm
  exact hh.pow 2

theorem RadNormal.balanced_column (h : RadNormal B j x e r K v)
    (b : H →L[ℂ] H) :
    RadWOT atTop (fun n => star (v n*b) * (v n*b)) (star b * e * b) := by
  refine ((h.col.mul_left (star b)).mul_right b).congr ?_
  intro n
  simp only [star_mul,mul_assoc]

theorem RadNormal.balanced_row (h : RadNormal B j x e r⁻¹ K v)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (he : RadCentralProj B e) (hr : 0 < r)
    (hb : b ∈ R) (hw : w ∈ R) (hs : e*w = w)
    (hl : FreqLink B j x e r (b*star b) w) :
    RadWOT atTop (fun n => (v n*b) * star (v n*b)) (r^2 • w) := by
  have h' := h.adjoint he (inv_pos.mpr hr)
  rw [inv_inv] at h'
  refine ((hl.sandwich hc hB (R.mul_mem hb (show star b ∈ R from star_mem hb)) hw hs h').smul_real (r^2)).congr ?_
  intro n
  simp only [star_smul,star_trivial,star_star,star_mul,smul_mul_assoc,mul_smul_comm,
    mul_assoc,smul_smul]
  rw [← sq,inv_pow,mul_inv_cancel₀ (by positivity),one_smul]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem StandardModular.rad_balanced_freq (d : StandardModular R x)
    (h : RadNormal B d.j x e r⁻¹ K v) (hB : B ≤ R)
    (he : RadCentralProj B e) (hr : 0 < r) (hb : b ∈ R) :
    Tendsto (fun n => ‖radFreq d.j 1 x (v n*b)‖^2) atTop
      (𝓝 (‖e (radFreq d.j r x b)‖^2)) := by
  refine rad_balanced_limit (h.column_energy he (radFreq d.j r x b)) ?_
  have h' : Tendsto (fun n => radFreq d.j r⁻¹ x (v n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h.freq
  have ht : Tendsto (fun n => r • d.j.right b (radFreq d.j r⁻¹ x (v n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,smul_zero] using
      ((d.j.right b).continuous.continuousAt.tendsto.comp h').const_smul r
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hprod := d.freq_product (hB (h.mem n)) hb r⁻¹ r
  rw [inv_mul_cancel₀ hr.ne'] at hprod
  simp only [hprod,add_sub_cancel_left]

theorem RadNormal.balanced_commutator (h : RadNormal B j x e r K v)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (he : RadCentralProj B e)
    (ha : a ∈ R) (hu : u ∈ R) (hl : FreqLink B j x e r a u)
    (b : H →L[ℂ] H) :
    Tendsto (fun n => ‖(v n*b*a - a*(v n*b)) x‖^2) atTop
      (𝓝 (‖e ((b*a-u*b) x)‖^2)) := by
  refine rad_balanced_limit (h.column_energy he ((b*a-u*b) x)) ?_
  have ht := (hl.strong hc hB ha hu h (b x)).neg
  rw [neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [sub_apply,mul_apply_eq_comp,map_sub]
  abel
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

universe uJ

/-- A uniform continuity estimate for finite frequency packets. The test
operators may belong to the ambient centralizer, and the row sums need
only be controlled along a single common refining filter. -/
theorem StandardModular.rad_packet_wot
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (r : J → ℝ)
      (y u : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ R) → (∀ i, u i ∈ R) →
      (∀ i, FreqLink B d.j x e (r i)⁻¹ a (u i)) →
      (∀ i, ∃ K f, RadNormal B d.j x e (r i)⁻¹ K f) →
      ‖∑ i, star (y i)*e*y i‖ ≤ C →
      (∀ (f : J → ℕ → H →L[ℂ] H), (∀ i, ∃ K, RadNormal B d.j x e (r i)⁻¹ K (f i)) →
        ∃ (l : Filter ℕ) (_ : l.NeBot) (w : H →L[ℂ] H), l ≤ atTop ∧ ‖w‖ ≤ C ∧
          RadWOT l (fun n => ∑ i, (f i n*y i)*star (f i n*y i)) w) →
      (∑ i, ‖radFreq d.j (r i) x (y i)‖^2) ≤ δ →
      (∑ i, ‖e ((y i*a-u i*y i) x)‖^2) < ε := by
  intro R B
  obtain ⟨t,ht,htest⟩ := d.rad_commutator_columns hx ha C (half_pos hε)
  refine ⟨t/2,half_pos ht,?_⟩
  intro J _ r y u hr hy hu hlink hf hc hw hs
  choose K f h using hf
  obtain ⟨l,hl,w,hfa,hn,hwot⟩ := hw f (fun i => ⟨K i,h i⟩)
  have hB : B ≤ R := fun _ hi => hi.1
  let F (n : ℕ) (i : J) := f i n*y i
  have hc' : RadWOT l (fun n => ∑ i, star (F n i)*F n i) (∑ i, star (y i)*e*y i) :=
    RadWOT.sum (f := fun n i => star (F n i)*F n i)
      (fun i => ((h i).balanced_column (y i)).mono hfa)
  have h' := htest J ℕ l F (fun n i => R.mul_mem (hB ((h i).mem n)) (hy i)) _ _ hc hn hc' hwot
  have hsum : Tendsto (fun n => ∑ i, ‖radFreq d.j 1 x (F n i)‖^2) l
      (𝓝 (∑ i, ‖e (radFreq d.j (r i) x (y i))‖^2)) :=
    (tendsto_finsetSum Finset.univ (fun i _ =>
      d.rad_balanced_freq (h i) hB he (hr i) (hy i))).mono_left hfa
  have hle : (∑ i, ‖e (radFreq d.j (r i) x (y i))‖^2) < t :=
    lt_of_le_of_lt ((Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (he.norm_point _) 2).trans hs) (half_lt_self ht)
  have hlim : Tendsto (fun n => ∑ i, ‖(F n i*a-a*F n i) x‖^2) l
      (𝓝 (∑ i, ‖e ((y i*a-u i*y i) x)‖^2)) :=
    (tendsto_finsetSum Finset.univ (fun i _ =>
      (h i).balanced_commutator d.codense hB he ha.1 (hu i) (hlink i) (y i))).mono_left hfa
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto hlim
  filter_upwards [h',hsum.eventually_lt tendsto_const_nhds hle] with n hn hm
  exact (hn hm.le).le
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

universe uJ

/-- The finite packet estimate from two families of frequency links. -/
theorem StandardModular.rad_packet
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (r : J → ℝ)
      (y u v : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ B) →
      (∀ i, u i ∈ B) → (∀ i, v i ∈ B) → (∀ i, e*v i=v i) →
      (∀ i, FreqLink B d.j x e (r i)⁻¹ a (u i)) →
      (∀ i, FreqLink B d.j x e (r i) (y i*star (y i)) (v i)) →
      (∀ i, ∃ K f, RadNormal B d.j x e (r i)⁻¹ K f) →
      ‖∑ i, star (y i)*e*y i‖ ≤ C → ‖∑ i, (r i)^2 • v i‖ ≤ C →
      (∑ i, ‖radFreq d.j (r i) x (y i)‖^2) ≤ δ →
      (∑ i, ‖e ((y i*a-u i*y i) x)‖^2) < ε := by
  intro R B
  obtain ⟨δ,hd,ht⟩ := d.rad_packet_wot hx ha he C hε
  refine ⟨δ,hd,?_⟩
  intro J _ r y u v hr hy hu hv hs hl hl' hf hc hw hδ
  have hB : B ≤ R := fun _ hi => hi.1
  refine ht J r y u hr (fun i => (hy i).1) (fun i => (hu i).1) hl hf hc ?_ hδ
  intro f h
  choose K hK using h
  refine ⟨atTop,inferInstance,_,le_rfl,hw,?_⟩
  exact RadWOT.sum (f := fun n i => (f i n*y i)*star (f i n*y i))
    (fun i => (hK i).balanced_row d.codense hB he (hr i) (hy i).1 (hv i).1 (hs i) (hl' i))
end PureSW
end
