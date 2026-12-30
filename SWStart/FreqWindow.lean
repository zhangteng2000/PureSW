import SWStart.FreqCorner
import SWStart.BandEstimate

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
def FreqAvailable (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (z : H →L[ℂ] H) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ a ∈ freqB S x, z*a=a ∧ a≠0 ∧
    AzBand d.m (closedBall s δ) (a x)

theorem StandardModular.freq_system
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) :
    AzSystem d.m (freqB S x) x := by
  unfold freqB
  rw [stableAlgebra_centralizer]
  apply azSystemOfCentralizer d.dense_F d.U_fixed
  · rw [← stableAlgebra_centralizer]
    exact d.stable_conjugate
  · rw [← stableAlgebra_centralizer]
    intro a ha
    exact (azSystemOfStandard d).sep _ ha.1

theorem FreqCenterProj.filter (hz : FreqCenterProj (freqB S x) z)
    (hx : ‖x‖=1) (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hza : z*a=a) (g : AzTransfer) :
    z*azFilter d.freq_system g a=azFilter d.freq_system g a := by
  apply ContinuousLinearMap.ext
  intro w
  rw [mul_apply_eq_comp,azFilterApply,
    ← z.integral_comp_comm (azFilterInt d.freq_system g a w)]
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [z.map_smul,← hz.flow hx d,← mul_apply_eq_comp z,hza]

theorem FreqCenterProj.band (hz : FreqCenterProj (freqB S x) z) (hx : ‖x‖=1)
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) :
    AzBand d.m (closedBall 0 0) (z x) := by
  intro f hf
  have hd := (d.fixed_iff _).mp ((d.center_iff hx hz.mem).mpr hz.com)
  have ht : saDefect (StarSubalgebra.centralizer ℂ S) x (z x)=azCoord azOrigin • z x := by
    simpa [azOrigin,azCoord] using hd
  have he : f azOrigin=0 := hf azOrigin (by simp [azOrigin])
    (by simp [azOrigin,azThetaZero])
  rw [d.m.eigen ht,he,zero_smul]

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
theorem freq_flat_nonzero {I : Set ℝ} (hI : IsClosed I) {v : H}
    (hv : AzBand d.m I v) (f : C(AzInterval,ℂ)) (t : AzInterval)
    (ht : (azRoot*f) t≠0) (hu : azTheta t.val ∉ I) :
    ∃ g : C(AzInterval,ℂ), d.m.ev g v=0 ∧ g t≠0 := by
  have h₁ : -1 < t.val := lt_of_le_of_ne t.property.1 (by
    intro e;apply ht;simp [azRoot,e.symm])
  have h₂ : t.val < 1 := lt_of_le_of_ne t.property.2 (by
    intro e;apply ht;simp [azRoot,e])
  have ht' : |t.val|<1 := abs_lt.mpr ⟨h₁,h₂⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hI.isOpen_compl.mem_nhds hu)
  let c := azTheta t.val
  let g := azFlat c 0 (δ/2) le_rfl (half_pos hδ)
  refine ⟨azLift g.toAzMask,hv _ ?_,?_⟩
  · intro s hs hi
    rw [azLiftApply _ _ hs]
    apply azFlatZero
    intro hh
    exact hsub (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hh).trans_lt (half_lt_self hδ))) hi
  · rw [azLiftApply _ _ ht']
    exact (azFlatOne c le_rfl (half_pos hδ) _ (Metric.mem_closedBall_self le_rfl)).trans_ne one_ne_zero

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
theorem freq_band_only_zero (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    {I : Set ℝ} (hI : IsClosed I) (ha : a ∈ freqB S x) (hza : z*a=a)
    (h : AzBand d.m I (a x)) (hn : ∀ t ∈ I, t≠0 → ¬FreqAvailable d z t) :
    AzBand d.m (closedBall 0 0) (a x) := by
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
    have hno := hn _ hu hu'
    unfold FreqAvailable at hno
    push Not at hno
    obtain ⟨δ,hδ,hn'⟩ := hno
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
