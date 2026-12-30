import SWStart.FreqProducts

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_normal {B : StarSubalgebra ℂ (H →L[ℂ] H)} (ha : a ∈ B)
    (h₁ : star a*a ∈ commutantAlgebra B)
    (h₂ : a*star a ∈ commutantAlgebra B) : star a*a=a*star a := by
  let C := star a*a-a*star a
  have hs : star C=C := by unfold C;rw [star_sub,star_mul,star_mul,star_star]
  have h : C*a=0 := by
    unfold C
    rw [sub_mul,(commutant_iff.mp h₁ _ ha).eq,mul_assoc a,sub_self]
  have k : C*star a=0 := by
    unfold C
    rw [sub_mul,(commutant_iff.mp h₂ _ (star_mem ha)).eq,mul_assoc (star a),sub_self]
  have he : star C*C=0 := by
    rw [hs]
    change C*(star a*a-a*star a)=0
    rw [mul_sub,← mul_assoc,← mul_assoc,h,k,zero_mul,zero_mul,sub_self]
  have ht : ‖star C*C‖=‖C‖*‖C‖ := CStarRing.norm_star_mul_self
  rw [he,norm_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_mul_self_eq_zero ht.symm))

theorem freq_normal_norm (h : star a*a=a*star a) (x : H) :
    ‖star a x‖=‖a x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← freq_qv_square,← freq_qv_square,star_star,h]

theorem freq_band_univ (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (v : H) : AzBand d.m Set.univ v := by
  intro f hf
  apply d.F_injective
  suffices he' : d.m.ev (azRoot*f) v=0 by
    rw [map_mul,d.m.root,mul_apply_eq_comp] at he'
    rw [map_zero]
    exact he'
  have he : azRoot*f=0 := by
    apply ContinuousMap.ext
    intro t
    rcases t.property.1.eq_or_lt with ht|ht
    · simp [azRoot,ht.symm]
    rcases t.property.2.eq_or_lt with hi|hi
    · simp [azRoot,hi]
    simp [hf t (abs_lt.mpr ⟨ht,hi⟩) (mem_univ _)]
  rw [he,map_zero,zero_apply]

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
theorem freq_gap_fixed {η : ℝ}
    (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    (hgap : ∀ t : ℝ, |t|<η → t≠0 → ¬FreqAvailable d z t)
    (ha : a ∈ freqB S x) (hza : z*a=a) (hd : δ<η)
    (h : AzBand d.m (closedBall 0 δ) (a x)) :
    a ∈ commutantAlgebra (freqB S x) := by
  apply (d.center_iff hx ha).mp
  apply azBandFixed
  apply freq_band_only_zero hx hz isClosed_closedBall ha hza h
  intro t ht
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at ht
  exact hgap t (ht.trans_lt hd)

theorem freq_available_small
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    (hna : ∃ a ∈ freqB S x, z*a=a ∧ ∃ b ∈ freqB S x, ¬Commute a b)
    {η : ℝ} (hη : 0<η) : ∃ t : ℝ, 0<t ∧ t<η ∧ FreqAvailable d z t := by
  by_contra! hn
  have hgap (t : ℝ) (ht : |t|<η) (hne : t≠0) : ¬FreqAvailable d z t := by
    intro hh
    rcases lt_or_gt_of_ne hne with h|h
    · exact hn (-t) (by linarith) (by rwa [abs_of_neg h] at ht) (hh.neg hz)
    · exact hn t h (by rwa [abs_of_pos h] at ht) hh
  have hall (s : ℝ) (hs : s≠0) : ¬FreqAvailable d z s := by
    intro hh
    let ρ := min (η/4) (|s|/2)
    have hρ : 0<ρ := lt_min (by linarith) (half_pos (abs_pos.mpr hs))
    have hρ₁ : ρ+ρ<η := by
      have h : ρ≤η/4 := min_le_left _ _
      linarith
    have hρ₂ : ρ < |s| := (min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr hs))
    obtain ⟨a,ha,hza,hne,hb⟩ := hh ρ hρ
    have hb' := azBandStar d.freq_system hρ.le ha hb
    have ha' : star a ∈ freqB S x := star_mem ha
    have hza' := freqSupported_star hz ha hza
    have h₁ : star a*a ∈ commutantAlgebra (freqB S x) := by
      apply freq_gap_fixed hx hz hgap (mul_mem ha' ha) (by rw [← mul_assoc,hza']) hρ₁
      simpa only [neg_add_cancel,mul_apply_eq_comp] using
        azBandMove d.freq_system hρ.le hρ.le ha' hb' hb
    have h₂ : a*star a ∈ commutantAlgebra (freqB S x) := by
      apply freq_gap_fixed hx hz hgap (mul_mem ha ha') (by rw [← mul_assoc,hza]) hρ₁
      simpa only [add_neg_cancel,mul_apply_eq_comp] using
        azBandMove d.freq_system hρ.le hρ.le ha hb hb'
    exact hne (azBandCentral hρ.le d (freqB_sub ha) hb
      (freq_normal_norm (freq_normal ha h₁ h₂) x) hρ₂)
  obtain ⟨a,ha,hza,b,hb,hab⟩ := hna
  have hk := freq_band_only_zero hx hz isClosed_univ ha hza (freq_band_univ d _)
    (fun s _ hs => hall s hs)
  exact hab (commutant_iff.mp ((d.center_iff hx ha).mp (azBandFixed hk)) b hb)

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
theorem FreqNonabelian.available
    (h : FreqNonabelian (freqB S x) e)
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖=1)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z) (hne : z≠0) (s : ℝ) :
    FreqAvailable d z s := by
  have hp (u : ℝ) (hu : 0≤u) : FreqAvailable d z u := by
    intro δ hδ
    obtain ⟨t,ht,hsmall,hh⟩ := freq_available_small d hx hz (h z hz hez hne) (half_pos hδ)
    let n := ⌊u/t⌋₊
    have h₁ : (n:ℝ)*t ≤ u := (le_div_iff₀ ht).mp
      (Nat.floor_le (div_nonneg hu ht.le))
    have h₂ : u<((n:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    obtain ⟨a,ha,hza,hn,hb⟩ := hh.mul_nat hx n (δ/2) (half_pos hδ)
    refine ⟨a,ha,hza,hn,azBandMono _ hb ?_⟩
    intro v hv
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hv ⊢
    rw [add_mul,one_mul] at hv h₂
    constructor <;> linarith
  rcases le_total 0 s with hs|hs
  · exact hp s hs
  · simpa only [neg_neg] using (hp (-s) (neg_nonneg.mpr hs)).neg hz

end PureSW
end
