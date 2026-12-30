import SWStart.FreqTimes

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
variable {I : Type*} [Fintype I] {w g : I → ℝ}

theorem freq_norm_sum (hw : ∀ i, 0≤w i) (h₁ : (∑ i, w i)=1)
    {A : I → H →L[ℂ] H} (hA : ∀ i, ‖A i‖=L) :
    ‖∑ i, w i • A i‖ ≤ L := by
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  calc
    _ = ∑ i, w i * L := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i),hA]
    _ = L := by rw [← Finset.sum_mul,h₁,one_mul]

theorem freq_qv_sum (A : I → H →L[ℂ] H) (w : I → ℝ) (J : Finset I) (v : H) :
    qv (∑ i ∈ J, w i • A i) v=∑ i ∈ J, w i * qv (A i) v := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [freq_qv_zero]
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,freq_qv_add,qv_smul,ih]

theorem BetaSource.freq_shift (h : BetaSource d e) (ha : a ∈ freqB S x)
    (w g : I → ℝ) (u v : ℝ) :
    (∑ i, w i • d.spin (u+g i) (h.act v a)) x =
      d.m.U u (h.act v (∑ i, w i • d.spin (g i) a) x) := by
  rw [h.freq_sum v (A := fun i => d.spin (g i) a) (fun i => d.stable_conjugate (g i) a ha)]
  simp only [sum_apply,smul_apply,h.spin v _ ha,d.spin_apply,
    d.m.U_add d.dense_F,mul_apply_eq_comp,map_sum,ContinuousLinearMap.map_smul_of_tower]

theorem CentralAverage.freq_shift (hc : CentralAverage d a z) (h : BetaSource d e)
    (ha : a ∈ freqB S x) (w g : I → ℝ) (u v : ℝ) :
    ‖(∑ i, w i • d.spin (u+g i) (h.act v a)) x-z x‖ =
      ‖(∑ i, w i • d.spin (g i) a) x-z x‖ := by
  have hm : (∑ i, w i • d.spin (g i) a) ∈ freqB S x :=
    freq_sum_mem (fun i => d.stable_conjugate (g i) a ha) w _
  rw [h.freq_shift ha]
  calc
    _ = ‖d.m.U u (h.act v (∑ i, w i • d.spin (g i) a) x-z x)‖ := by
      rw [map_sub,hc.fix]
    _ = _ := by rw [unitary_preserves_norm (d.m.unitary u),h.freq_near hc.mem hc.comm hm]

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
theorem CentralAverage.freq_square_value (hc : CentralAverage d (star a*a) z)
    (ha : a ∈ freqB S x) : qv z (a x)=‖z x‖^2 := by
  rw [← freq_qv_square z,qv,qv,mul_apply_eq_comp,← adj_pair z,
    ← hc.test _ hc.fix,mul_apply_eq_comp,← adj_pair a,
    ← mul_apply_eq_comp a z,← (commutant_iff.mp hc.comm _ ha).eq,
    mul_apply_eq_comp,adj_pair z,hc.self]

theorem CentralAverage.freq_square_pos (hc : CentralAverage d (star a*a) z)
    (ha : a ∈ freqB S x) (hne : a≠0) : 0 < ‖z x‖^2 := by
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have hh := hc.freq_test
  rw [freq_qv_square,qv,he,inner_zero_right,map_zero] at hh
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d ha hne))).ne hh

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
theorem freq_spin_square (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (t : ℝ) (a : H →L[ℂ] H) (y : H) :
    qv (d.spin t (star a*a)) y=‖d.spin t a y‖^2 := by
  rw [d.spin_mul,← d.spin_star,freq_qv_square]

theorem BetaSource.freq_spin_square (h : BetaSource d e)
    (ha : a ∈ freqB S x) (t v : ℝ) :
    ‖h.act v a (d.spin t a x)‖^2 =
      qv (d.spin (-t) (h.act v (star a*a))) (a x) := by
  rw [h.map_mul v (star_mem ha) ha,h.map_star v ha,PureSW.freq_spin_square,
    d.spin_apply,StandardModular.spin,mul_apply_eq_comp,d.m.star_U,
    neg_neg,mul_apply_eq_comp,unitary_preserves_norm (d.m.unitary _)]

theorem FreqSymmetric.freq_flip {I : Type*} [Fintype I] {w g : I → ℝ}
    (hw : FreqSymmetric w g) (h : BetaSource d e) (ha : a ∈ freqB S x) (t v : ℝ) :
    (∑ i, w i * ‖h.act v a (d.spin (t+g i) a x)‖^2) =
      ∑ i, w i * qv (d.spin (-t+g i) (h.act v (star a*a))) (a x) := by
  rw [hw.flip (fun u => ‖h.act v a (d.spin (t+u) a x)‖^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.freq_spin_square ha,show -(t + -g i) = -t + g i by ring]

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
theorem CentralAverage.freq_symmetric (hc : CentralAverage d a z)
    (h : BetaSource d e) (ha : a ∈ freqB S x) (y : H) {η : ℝ} (hη : 0<η) :
    ∃ (I : Type) (_ : Fintype I) (w g : I → ℝ), FreqSymmetric w g ∧
      ∀ u v : ℝ, qv z y - η ≤ (∑ i, w i * qv (d.spin (u+g i) (h.act v a)) y) ∧
        (∑ i, w i * qv (d.spin (u+g i) (h.act v a)) y) ≤ qv z y + η := by
  obtain ⟨δ,hδ,hδ'⟩ := freq_qv_small d
    (show 0<‖a‖+‖z‖+1 by positivity) y hη
  obtain ⟨I,hI,w,g,hw,h₁,ht⟩ := hc.freq_times hδ
  refine ⟨I × I,inferInstance,?_⟩
  apply freq_symmetrize (F := fun u v => qv (d.spin u (h.act v a)) y) (g:=g) hw h₁
  intro u v
  let A (i : I) := d.spin (u+g i) (h.act v a)
  have hm (i : I) : A i ∈ freqB S x := d.stable_conjugate _ _ (h.mem v ha)
  have hn (i : I) : ‖A i‖=‖a‖ := by
    unfold A
    rw [StandardModular.spin,CStarRing.norm_mul_mem_unitary _ (star_unitary_mem (d.m.unitary _)),
      CStarRing.norm_mem_unitary_mul _ (d.m.unitary _),h.norm_act _ ha]
  have hk : ‖(∑ i, w i • A i)-z‖ ≤ ‖a‖+‖z‖+1 := by
    apply (norm_sub_le _ _).trans
    exact (add_le_add (freq_norm_sum hw h₁ hn) le_rfl).trans (le_add_of_nonneg_right zero_le_one)
  have he : ‖((∑ i, w i • A i)-z) x‖ < δ := by
    rw [sub_apply]
    unfold A
    rw [hc.freq_shift h ha]
    exact ht
  have hh := hδ' _ (freqB_sub ((freqB S x).sub_mem (freq_sum_mem hm w _) hc.mem)) hk he
  rw [qv_sub,freq_qv_sum,abs_lt] at hh
  change qv z y - η ≤ (∑ i, w i * qv (A i) y) ∧
    (∑ i, w i * qv (A i) y) ≤ qv z y + η
  constructor <;> linarith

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
/-- Uniform two-sided bounds for the same symmetric law of time translations.
Only a nonzero element of the stable algebra is needed. -/
theorem BetaSource.freq_symmetric (h : BetaSource d e) (ha : a ∈ freqB S x) (hn : a≠0) :
    ∃ C : ℝ, 0<C ∧ ∃ (I : Type) (_ : Fintype I) (w g : I → ℝ), FreqSymmetric w g ∧
      (∀ t : ℝ, C/2 ≤ (∑ i, w i * ‖d.spin (t+g i) a (a x)‖^2) ∧
        (∑ i, w i * ‖d.spin (t+g i) a (a x)‖^2) ≤ 3*C/2) ∧
      ∀ t v : ℝ, C/2 ≤ (∑ i, w i * ‖h.act v a (d.spin (t+g i) a x)‖^2) ∧
        (∑ i, w i * ‖h.act v a (d.spin (t+g i) a x)‖^2) ≤ 3*C/2 := by
  have hm : star a*a ∈ freqB S x := mul_mem (star_mem ha) ha
  obtain ⟨z,hc⟩ := d.average h.unit hm (by rw [star_mul,star_star])
  have hp := hc.freq_square_pos ha hn
  obtain ⟨I,hI,w,g,hs,hh⟩ := hc.freq_symmetric h hm (a x) (half_pos hp)
  rw [hc.freq_square_value ha,show ‖z x‖^2 - ‖z x‖^2/2 = ‖z x‖^2/2 by ring,
    show ‖z x‖^2 + ‖z x‖^2/2 = 3*‖z x‖^2/2 by ring] at hh
  refine ⟨_,hp,I,hI,w,g,hs,?_,?_⟩
  · intro t
    simpa only [h.at_zero hm,PureSW.freq_spin_square] using hh t 0
  · intro t v
    rw [hs.freq_flip h ha]
    exact hh (-t) v

end PureSW
end
