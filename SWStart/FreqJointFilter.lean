import SWStart.FreqSecond

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_band_filter (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    {I : Set ℝ} (hI : IsClosed I) (ha : a ∈ freqB S x) (hza : z*a=a)
    (h : AzBand d.m I (a x)) (hna : a ∉ commutantAlgebra (freqB S x)) :
    ∃ s ∈ I, s≠0 ∧ ∀ δ : ℝ, 0<δ → ∃ g : AzTransfer,
      azFilter d.freq_system g a ∈ freqB S x ∧
      z*azFilter d.freq_system g a=azFilter d.freq_system g a ∧
      azFilter d.freq_system g a≠0 ∧
      AzBand d.m (closedBall s δ) (azFilter d.freq_system g a x) := by
  by_contra! hn
  apply hna
  apply (d.center_iff hx ha).mp
  apply azBandFixed
  intro f hf
  apply d.F_injective
  suffices he' : d.m.ev (azRoot*f) (a x)=0 by
    rw [map_mul,d.m.root,mul_apply_eq_comp] at he'
    rw [map_zero]
    exact he'
  apply d.m.kill
  intro t ht
  by_cases hu : azTheta t.val ∈ I
  · have h₁ : -1 < t.val := lt_of_le_of_ne t.property.1 (by
      intro e;apply ht;simp [azRoot,e.symm])
    have h₂ : t.val < 1 := lt_of_le_of_ne t.property.2 (by
      intro e;apply ht;simp [azRoot,e])
    have ht' : |t.val|<1 := abs_lt.mpr ⟨h₁,h₂⟩
    have hu' : azTheta t.val≠0 := by
      intro he
      have hh := hf t ht' (by rw [he];exact Metric.mem_closedBall_self le_rfl)
      exact ht (by simp [hh])
    obtain ⟨δ,hδ,hn'⟩ := hn _ hu hu'
    let c := azTheta t.val
    let g := azFlat c 0 δ le_rfl hδ
    have he : azFilter d.freq_system g a=0 := by
      by_contra hne
      apply hn' _ (azFilterMem d.freq_system g ha) (hz.filter hx d hza g) hne
      rw [azFilterAt]
      exact azBandFiltered d.m _ le_rfl hδ
    refine ⟨azLift g.toAzMask,?_,?_⟩
    · rw [← azFilterAt d.freq_system g a,he,zero_apply]
    · rw [azLiftApply _ _ ht']
      exact (azFlatOne c le_rfl hδ _ (Metric.mem_closedBall_self le_rfl)).trans_ne one_ne_zero
  · exact freq_flat_nonzero hI h f t ht hu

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
/-- A nonzero operator admits translates that interact with every nonzero
left multiplier on a smaller central corner. -/
theorem StandardModular.freq_overlap
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖=1)
    (hz : FreqCenterProj (freqB S x) z)
    (ha : a ∈ freqB S x) (hza : z*a=a) (hn : a≠0) :
    ∃ f, FreqCenterProj (freqB S x) f ∧ z*f=f ∧ f≠0 ∧
      ∀ b ∈ freqB S x, f*b=b → b≠0 → ∃ t, b*(d.m.U t*a*star (d.m.U t))≠0 := by
  have ha' : star a ∈ freqB S x := star_mem ha
  have hh : a*star a ∈ freqB S x := mul_mem ha ha'
  obtain ⟨Y,hY⟩ := d.average hx hh (by rw [star_mul,star_star])
  have hy : 0<qv Y (z x) := by
    rw [hY.center_test hx hh hz,show a*star a=star (star a)*star a by rw [star_star],
      freq_qv_square,← mul_apply_eq_comp,← hz.commutes ha',freqSupported_star hz ha hza]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d ha' (mt star_eq_zero.mp hn)))
  obtain ⟨f,hf,hzf,hfn,c,hc,hc'⟩ := freq_slice (freqB_center S x) hz hY.mem hY.comm hY.self hy
  refine ⟨f,hf,hzf,hfn,?_⟩
  intro b hb hfb hbn
  by_contra! hzero
  have h₀ : b*Y=0 := by
    apply hY.left_ann hb
    intro t
    have ht : b*(d.m.U t*a)=0 := by
      have hh := congrArg (fun T => T*d.m.U t) (hzero t)
      rw [mul_assoc b,mul_assoc (d.m.U t*a),(d.m.unitary t).1,mul_one,zero_mul] at hh
      exact hh
    rw [mul_apply_eq_comp,← mul_apply_eq_comp (d.m.U t) a,← mul_apply_eq_comp b,ht,zero_apply]
  have ht := (hc' (b x)).1
  rw [← mul_apply_eq_comp,hfb,qv,← mul_apply_eq_comp,
    (commutant_iff.mp hY.comm _ hb).eq,h₀,zero_apply,inner_zero_right,map_zero] at ht
  exact ht.not_gt (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d hb hbn))))

end PureSW
end
