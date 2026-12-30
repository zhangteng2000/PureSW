import SWStart.FreqSpectrum

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_seed_radius (hr : 0<r) (hL : (r⁻¹)^2<L) (hδ : 0<δ) :
    ∃ t : ℝ, 0<t ∧ Real.exp (-Real.log r+t)^2<L ∧
      (r*(Real.exp (-Real.log r+t)-Real.exp (-Real.log r-t)))^2<δ := by
  let f (t : ℝ) := Real.exp (-Real.log r+t)^2
  let g (t : ℝ) := (r*(Real.exp (-Real.log r+t)-Real.exp (-Real.log r-t)))^2
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have h₁ : f 0<L := by simpa [f,Real.exp_neg,Real.exp_log hr] using hL
  have h₂ : g 0<δ := by simpa [g] using hδ
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), f t<L := (hf.continuousWithinAt).eventually (gt_mem_nhds h₁)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), g t<δ := (hg.continuousWithinAt).eventually (gt_mem_nhds h₂)
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and (ht.and hu)).exists

theorem freq_seed_bounds (hr : 0<r) (ht : 0<t)
    (h₁ : Real.exp (-Real.log r+t)^2<L)
    (h₂ : (r*(Real.exp (-Real.log r+t)-Real.exp (-Real.log r-t)))^2<δ)
    (ha : a ∈ freqB S x) (h : AzBand d.m (closedBall (Real.log r) t) (a x)) :
    ‖star a x‖^2 ≤ L*‖a x‖^2 ∧ ‖radFreq d.j r x a‖^2 ≤ δ*‖a x‖^2 := by
  have hnorm := azBandKMSNorm d (freqB_sub ha) ht.le h
  have herr := azBandKMSError d (freqB_sub ha) ht.le h
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h₁.le (sq_nonneg _)
  · have he : radFreq d.j r x a= -(r • (d.j.J (star a x) -
        (Real.exp (-Real.log r) : ℂ) • a x)) := by
      rw [radFreq,smul_sub,neg_sub,Complex.coe_smul,smul_smul,
        Real.exp_neg,Real.exp_log hr,mul_inv_cancel₀ hr.ne',one_smul]
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left herr hr.le) 2).trans
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right h₂.le (sq_nonneg _)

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
theorem StandardModular.freq_seeds
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (h : FreqNonabelian (freqB S x) e)
    (hr : 0<r) (hL : (r⁻¹)^2<L) :
    FreqSeeds (freqB S x) d.j x e r L := by
  intro z hz hez hne δ hδ
  obtain ⟨t,ht,h₁,h₂⟩ := freq_seed_radius hr hL hδ
  obtain ⟨a,ha,hza,hn,hb⟩ := h.available d hx hz hez hne (Real.log r) t ht
  refine ⟨a,ha,hza,hn,?_⟩
  intro f hf
  apply freq_seed_bounds hr ht h₁ h₂ (mul_mem hf.mem ha)
  simpa only [zero_add,mul_apply_eq_comp] using
    azBandMove d.freq_system le_rfl ht.le hf.mem (hf.band hx d) hb

theorem StandardModular.freq_full_mass
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (h : FreqNonabelian (freqB S x) e)
    (hr : 0<r) (hL : (r⁻¹)^2<L)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z) (hne : z≠0) :
    FreqMassSequence (freqB S x) d.j x z r (freqCenterMass L) :=
  d.freq_mass_sequence hx hr ((sq_nonneg _).trans_lt hL)
    (d.freq_seeds hx h hr hL) hz hez hne

end PureSW
end
