import SWStart.FreqPiece

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {y : H} {t : ℝ}

theorem freq_on_part (hz : FreqCenterProj (freqB S x) z) (hy : z x=t • y)
    (ha : a ∈ freqB S x) (j : ModConj H) (r : ℝ) :
    (z*a) x=t • a y ∧ radFreq j r x (z*a)=t • radFreq j r y a := by
  have he : (z*a) x=t • a y := by
    rw [hz.commutes ha,mul_apply_eq_comp,hy,← Complex.coe_smul,map_smul,Complex.coe_smul]
  refine ⟨he,?_⟩
  have hs : star (z*a) x=t • star a y := by
    rw [star_mul,hz.sa,mul_apply_eq_comp,hy,← Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [radFreq,radFreq,he,hs,map_smul,smul_sub,smul_comm r t]

theorem freq_unit_vector (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z) (hne : z≠0) :
    ∃ y : H, ‖y‖=1 ∧ z x=‖z x‖ • y ∧ d.j.J y=y ∧ ∀ s, d.m.U s y=y := by
  have hn := freq_sep d hz.mem hne
  have hp := norm_ne_zero_iff.mpr hn
  refine ⟨‖z x‖⁻¹ • z x,?_,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hp]
  · rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  · rw [map_smul,hz.conj hx d]
  · intro s
    rw [← Complex.coe_smul,map_smul,(d.center_iff hx hz.mem).mpr hz.com s]

theorem CentralAverage.at_part (h : CentralAverage d a Y)
    (ha : a ∈ freqB S x) (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    (hy : z x=t • y) (ht : 0<t) :
    Y y ∈ closure (convexHull ℝ (range (fun i => d.m.U i (a y)))) := by
  have k := h.cut hx hz
  have h₁ := (freq_on_part hz hy ha d.j 0).1
  have h₂ := (freq_on_part hz hy h.mem d.j 0).1
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  refine radFreq_orbit_projection d.m.unitary
    (fun i j => ⟨i+j,(d.m.U_add d.dense_F i j).symm⟩) ?_ ?_
  · intro i
    have hh := k.fix i
    rw [h₂,← Complex.coe_smul,map_smul] at hh
    exact smul_right_injective _ ht' hh
  · intro w hw
    have hh := k.test w hw
    rw [h₁,h₂,← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_smul_right] at hh
    exact mul_left_cancel₀ ht' hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {y : H}

theorem FreqSeeds.normalized (h : FreqSeeds (freqB S x) d.j x e r L)
    (hx : ‖x‖=1) (hL : 0<L) (hz : FreqCenterProj (freqB S x) z)
    (hez : e*z=z) (hne : z≠0) (hy : z x=‖z x‖ • y) (hδ : 0<δ) :
    ∃ a ∈ freqB S x, 1/(2*(1+L))≤‖a y‖^2 ∧ ‖radFreq d.j r y a‖^2≤δ ∧
      ∃ Y ∈ commutantAlgebra (freqB S x), ‖Y‖≤4 ∧
        Y y ∈ closure (convexHull ℝ (range (fun i => d.m.U i (freqSquare a y)))) := by
  obtain ⟨f,hf,hzf,hhalf,a,ha,hfa,h₁,h₂,Y,hY,hY'⟩ :=
    h.cover hx hz hez hne (half_pos hδ)
  have hα := norm_pos_iff.mpr (freq_sep d hz.mem hne)
  have hα' := sq_pos_of_pos hα
  have hza : z*a=a := mvn_mul_chain hzf hfa
  obtain ⟨h₃,h₄⟩ := freq_on_part hz hy ha d.j r
  rw [hza] at h₃ h₄
  have hnorm : ‖a x‖^2=‖z x‖^2*‖a y‖^2 := by
    rw [h₃,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hα]
  have herr : ‖radFreq d.j r x a‖^2=‖z x‖^2*‖radFreq d.j r y a‖^2 := by
    rw [h₄,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hα]
  have ht := hY' x
  rw [hY.freq_test,freqSquare_qv] at ht
  have hupper : ‖a x‖^2≤2*‖z x‖^2 := by
    have ht' := mvn_norm_diff hz.mvn hf.mvn hzf x
    linarith only [ht.2,ht',sq_nonneg ‖z x-f x‖,sq_nonneg ‖star a x‖]
  refine ⟨a,ha,?_,?_,Y,hY.comm,?_,hY.at_part (freqSquare_mem ha) hx hz hy hα⟩
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hα'
    rw [mul_one,← mul_assoc,← hnorm]
    linarith only [ht.1,hhalf,h₁]
  · apply le_of_mul_le_mul_left _ hα'
    rw [← herr]
    exact h₂.trans ((mul_le_mul_of_nonneg_left hupper (half_pos hδ).le).trans_eq (by ring))
  · apply freq_qv_bound hY.self
    intro w
    have hf' : ‖f w‖≤‖w‖ := (f.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hf.mvn.bound)
    exact ⟨(sq_nonneg _).trans (hY' w).1,(hY' w).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf' 2) (by norm_num))⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
theorem freq_recover_on_unit {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    (d : StandardModular R x) (hB : ∃ T, B=StarSubalgebra.centralizer ℂ T)
    (hsub : B ≤ R) {y : H} (hy : ‖y‖=1) (hj : d.j.J y=y)
    (hfix : ∀ s, d.m.U s y=y) (hr : 0<r) (hL : 0<L)
    (h : ∀ δ : ℝ, 0<δ → ∃ a : H →L[ℂ] H,
      (∀ s, d.m.U s*a*star (d.m.U s) ∈ B) ∧
      1/(2*(1+L))≤‖a y‖^2 ∧ ‖radFreq d.j r y a‖^2≤δ ∧
      ∃ Y ∈ commutantAlgebra B, ‖Y‖≤4 ∧
        Y y ∈ closure (convexHull ℝ (range (fun i => d.m.U i (freqSquare a y))))) :
    RadFreqSequence B d.j y r (freqCenterMass L) := by
  have hm (b) (hb : b ∈ B) : d.j.mirror b ∈ commutantAlgebra B :=
    commutant_iff.mpr (fun _ ha => commutant_iff.mp (d.mirror_left _ (hsub hb)) _ (hsub ha))
  obtain ⟨T,rfl⟩ := hB
  apply radFreq_choose
  intro ε hε
  have hc : 0<1/(2*(1+L)) := by positivity
  obtain ⟨δ,hd,hrec⟩ := radFreq_orbit_recover hm hj hy hc (by norm_num : (2:ℝ)≤8) hε r
  obtain ⟨a,ha,h₀,he,Y,hY,hn,hv⟩ := h δ hd
  let A (s : ℝ) := d.m.U s*a*star (d.m.U s)
  have h₁ (s : ℝ) : ‖A s y‖=‖a y‖ :=
    (radFreq_transport (d.m.unitary s) (hfix s) (d.J_U s) a r).1
  have h₂ (s : ℝ) : ‖radFreq d.j r y (A s)‖=‖radFreq d.j r y a‖ :=
    (radFreq_transport (d.m.unitary s) (hfix s) (d.J_U s) a r).2.1
  have h₃ (s : ℝ) :
      (star (A s)*A s + A s*star (A s)) y=d.m.U s (freqSquare a y) :=
    (radFreq_transport (d.m.unitary s) (hfix s) (d.J_U s) a r).2.2
  refine hrec ℝ A ha Y hY (hn.trans (by norm_num)) ?_ ?_ r hr le_rfl ?_
  · simpa only [h₃] using hv
  · intro s
    rwa [h₁]
  · intro s
    change ‖radFreq d.j r y (A s)‖^2 ≤ δ
    rwa [h₂]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
theorem freq_sequence_restore (hz : FreqCenterProj (freqB S x) z)
    {y : H} {j : ModConj H} {m : ℝ}
    (he : z x=‖z x‖ • y) (h : RadFreqSequence (freqB S x) j y r m) :
    FreqMassSequence (freqB S x) j x z r m := by
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := h
  refine ⟨fun n => z*U n,fun n => mul_mem hz.mem (hU n),?_,?_,?_,?_⟩
  · intro n
    exact (norm_mul_le z (U n)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hz.mvn.bound).trans (h₁ n))
  · intro n
    rw [← mul_assoc,hz.sq]
  · intro n
    rw [(freq_on_part hz he (hU n) j r).1,norm_smul,mul_pow,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),mul_comm m]
    exact mul_le_mul_of_nonneg_left (h₂ n) (sq_nonneg _)
  · have ht := h₃.const_mul ‖z x‖
    rw [mul_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro n
    change ‖z x‖ * ‖radFreq j r y (U n)‖ = ‖radFreq j r x (z*U n)‖
    rw [(freq_on_part hz he (hU n) j r).2,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]

theorem StandardModular.freq_mass_sequence
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (hr : 0<r) (hL : 0<L)
    (h : FreqSeeds (freqB S x) d.j x e r L)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z) (hne : z≠0) :
    FreqMassSequence (freqB S x) d.j x z r (freqCenterMass L) := by
  obtain ⟨y,hy,he,hj,hfix⟩ := freq_unit_vector d hx hz hne
  apply freq_sequence_restore hz he
  apply freq_recover_on_unit d (freqB_center S x) (fun _ ha => freqB_sub ha) hy hj hfix hr hL
  intro δ hδ
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := h.normalized hx hL hz hez hne he hδ
  exact ⟨a,fun s => d.stable_conjugate s _ ha,h₁,h₂,h₃⟩

end PureSW
end
