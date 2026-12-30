import SWStart.FreqSupport
import SWStart.BetaRepresentation
import SWStart.BetaModular

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_qv_small
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    {M η : ℝ} (hM : 0<M) (v : H) (hη : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      ‖a‖ ≤ M → ‖a x‖ < δ → |qv a v| < η := by
  by_contra! hn
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A ha hu hv hq using fun n => hn (δ n) (hδ n)
  have hx : Tendsto (fun n => A n x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hv n).le) ht
  have hs : Tendsto (fun n => A n v) atTop (𝓝 0) := by
    apply DenseRange.induction_on d.codense (p := fun z => Tendsto (fun n => A n z)
      atTop (𝓝 0)) v
    · apply strong_zero_closed (C := M) hM
      exact Eventually.of_forall (fun n z => ((A n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _)))
    intro c
    have hh := (c.val.continuous.tendsto 0).comp hx
    rw [map_zero] at hh
    apply hh.congr'
    filter_upwards with n
    exact DFunLike.congr_fun (commutant_iff.mp c.property _ (ha n)).eq x
  have hf : Continuous (fun w : H => |RCLike.re ⟪v,w⟫_ℂ|) := by fun_prop
  have hh := (hf.tendsto 0).comp hs
  simp only [inner_zero_right,map_zero,abs_zero] at hh
  exact hη.not_ge (ge_of_tendsto hh (Eventually.of_forall hq))

theorem CentralAverage.freq_times (hc : CentralAverage d a z)
    {η : ℝ} (hη : 0<η) :
    ∃ (I : Type) (_ : Fintype I) (w g : I → ℝ), (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
      ‖(∑ i, w i • d.spin (g i) a) x - z x‖ < η := by
  have hh := radFreq_orbit_projection d.m.unitary
    (fun i j => ⟨i+j,(d.m.U_add d.dense_F i j).symm⟩) hc.fix hc.test
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hh η hη
  obtain ⟨I,hI,w,W,hw,h₁,hW,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose g hg using hW
  refine ⟨I,hI,w,g,hw,h₁,?_⟩
  rw [dist_comm,dist_eq_norm] at he
  simpa only [ContinuousLinearMap.sum_apply,smul_apply,d.spin_apply,hg] using he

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
variable {I : Type*} [Fintype I] {w g : I → ℝ}

theorem freq_sum_mem {A : I → H →L[ℂ] H}
    (ha : ∀ i, A i ∈ B) (w : I → ℝ) (J : Finset I) :
    (∑ i ∈ J, w i • A i) ∈ B := by
  apply B.sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact B.smul_mem (ha i) _

theorem BetaSource.freq_sum (h : BetaSource d e) (t : ℝ) {A : I → H →L[ℂ] H}
    (ha : ∀ i, A i ∈ freqB S x) (w : I → ℝ) (J : Finset I) :
    h.act t (∑ i ∈ J, w i • A i) = ∑ i ∈ J, w i • h.act t (A i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact h.central_fix t (zero_mem _) (fun _ _ => Commute.zero_left _)
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← Complex.coe_smul,← Complex.coe_smul,
      h.map_add t ((freqB S x).smul_mem (ha i) _) (freq_sum_mem ha w J),
      h.map_smul t (ha i),ih]

theorem BetaSource.freq_near (h : BetaSource d e) (hz : z ∈ freqB S x)
    (hc : z ∈ commutantAlgebra (freqB S x)) (ha : a ∈ freqB S x) (t : ℝ) :
    ‖h.act t a x - z x‖=‖a x-z x‖ := by
  have ht : h.act t (a-z)=h.act t a-z := by
    have hh := h.map_add t ((freqB S x).sub_mem ha hz) hz
    rw [sub_add_cancel,h.central_fix t hz (commutant_iff.mp hc)] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  have hh := h.norm_unit t ((freqB S x).sub_mem ha hz)
  rw [ht,sub_apply,sub_apply] at hh
  exact hh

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
variable {I : Type*} [Fintype I] {w g : I → ℝ}

/-- A finite probability law on time shifts invariant under reflection. -/
structure FreqSymmetric (w g : I → ℝ) : Prop where
  nonneg : ∀ i, 0≤w i
  prob : (∑ i, w i)=1
  flip : ∀ f : ℝ → ℝ, (∑ i, w i * f (g i)) = ∑ i, w i * f (-(g i))

theorem freq_symmetrize (hw : ∀ i, 0≤w i) (h₁ : (∑ i, w i)=1)
    {F : ℝ → ℝ → ℝ} {c C : ℝ}
    (hh : ∀ u v : ℝ,
      c ≤ (∑ i, w i * F (u+g i) v) ∧ (∑ i, w i * F (u+g i) v) ≤ C) :
    ∃ W G : I × I → ℝ, FreqSymmetric W G ∧
      ∀ u v : ℝ, c ≤ (∑ i, W i * F (u+G i) v) ∧ (∑ i, W i * F (u+G i) v) ≤ C := by
  let W (k : I × I) := w k.1 * w k.2
  let G (k : I × I) := g k.2 - g k.1
  refine ⟨W,G,⟨fun k => mul_nonneg (hw k.1) (hw k.2),?_,?_⟩,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [W,← Finset.mul_sum,h₁,mul_one]
  · intro f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [W,G,neg_sub,mul_comm (w j) (w i)]
  · intro u v
    have he : (∑ i, W i * F (u+G i) v)=
        ∑ j, w j * ∑ i, w i * F (u-g j+g i) v := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [W,G,mul_assoc,show u+(g i-g j)=u-g j+g i by ring]
    rw [he]
    constructor
    · exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hh (u-g i) v).1 (hw i)))
    · exact (Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hh (u-g i) v).2 (hw i))).trans
        (by rw [← Finset.sum_mul,h₁,one_mul])

end PureSW
end
