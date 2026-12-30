import SWStart.FreqJointGeometry
import SWStart.FreqSpectrum

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
variable {Q : ℝ → ℝ → (H →L[ℂ] H) → Prop}

theorem FreqSecond.noncentral_point (h : FreqSecond d e Q) (hx : ‖x‖=1)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z)
    (ha : a ∈ freqB S x) (hza : z*a=a)
    (hn : a ∉ commutantAlgebra (freqB S x)) {I : Set ℝ} (hI : IsClosed I)
    (hb : AzBand d.m I (a x)) (hu : 0≤u) (hq : Q t u a)
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃ v ∈ I, ∃ v' w' : ℝ, |v'-v| ≤ ρ ∧ v'≠0 ∧ |w'-t| ≤ u ∧ FreqJointPoint d Q z v' w' := by
  obtain ⟨v,hv,hne,hv'⟩ := freq_band_filter hx hz hI ha hza hb hn
  let δ := min ρ (|v|/2)
  have hδ : 0<δ := lt_min hρ (half_pos (abs_pos.mpr hne))
  obtain ⟨g,hg,hzg,hgn,hg'⟩ := hv' δ hδ
  have hea : e*a=a := by rw [← hza,← mul_assoc,hez]
  obtain ⟨v',w',hu',hw',hp⟩ := h.point hz hez hg hzg hgn hδ.le hu hg' (h.filter ha hea hq g)
  refine ⟨v,hv,v',w',hu'.trans (min_le_left _ _),?_,hw',hp⟩
  intro he
  rw [he,zero_sub,abs_neg] at hu'
  exact (hu'.trans (min_le_right _ _)).not_gt (half_lt_self (abs_pos.mpr hne))

theorem FreqSecond.axis (h : FreqSecond d e Q) (hx : ‖x‖=1)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z)
    (ha : a ∈ freqB S x) (hza : z*a=a) (hn : a≠0)
    {ρ : ℝ} (hρ : 0<ρ) (hs : ρ < |s|)
    (hb : AzBand d.m (closedBall s ρ) (a x)) (hq : Q t ρ a)
    (hzero : ∀ v w : ℝ, |v| ≤ 3*ρ → |w| ≤ 3*ρ → FreqJointPoint d Q z v w → v*w=0) :
    ∃ v : ℝ, v≠0 ∧ |v| ≤ 3*ρ ∧ FreqJointPoint d Q z v 0 := by
  have hc (b) (hm : b ∈ freqB S x) (hz' : z*b=b)
      (hb' : AzBand d.m (closedBall 0 (ρ+ρ)) (b x)) (hq' : Q 0 (ρ+ρ) b)
      (hh : b ∉ commutantAlgebra (freqB S x)) :
      ∃ v : ℝ, v≠0 ∧ |v| ≤ 3*ρ ∧ FreqJointPoint d Q z v 0 := by
    obtain ⟨u,hu,v,w,hv,hv',hw,hp⟩ := h.noncentral_point hx hz hez hm hz' hh
      isClosed_closedBall hb' (by positivity) hq' hρ
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hu
    rw [sub_zero] at hw
    have hh' : |v| ≤ 3*ρ := by linarith [abs_sub_abs_le_abs_sub v u]
    have he := (mul_eq_zero.mp (hzero v w hh' (by linarith) hp)).resolve_left hv'
    rw [he] at hp
    exact ⟨v,hv',hh',hp⟩
  have ha' : star a ∈ freqB S x := star_mem ha
  have hza' := freqSupported_star hz ha hza
  have hea : e*a=a := by rw [← hza,← mul_assoc,hez]
  have hea' : e*star a=star a := by rw [← hza',← mul_assoc,hez]
  have hb' := azBandStar d.freq_system hρ.le ha hb
  have hq' := h.star_band ha hea hq
  by_cases h₁ : star a*a ∈ commutantAlgebra (freqB S x)
  · by_cases h₂ : a*star a ∈ commutantAlgebra (freqB S x)
    · exact (hn (azBandCentral hρ.le d (freqB_sub ha) hb
        (freq_normal_norm (freq_normal ha h₁ h₂) x) hs)).elim
    · refine hc _ (mul_mem ha ha') (by rw [← mul_assoc,hza]) ?_ ?_ h₂
      · simpa only [add_neg_cancel,mul_apply_eq_comp] using
          azBandMove d.freq_system hρ.le hρ.le ha hb hb'
      · simpa only [add_neg_cancel] using h.mul_band ha hea ha' hea' hq hq'
  · refine hc _ (mul_mem ha' ha) (by rw [← mul_assoc,hza']) ?_ ?_ h₁
    · simpa only [neg_add_cancel,mul_apply_eq_comp] using
        azBandMove d.freq_system hρ.le hρ.le ha' hb' hb
    · simpa only [neg_add_cancel] using h.mul_band ha' hea' ha hea hq' hq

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
variable {Q : ℝ → ℝ → (H →L[ℂ] H) → Prop}

/-- A packet with first-coordinate frequency r and second-coordinate frequency
zero translates at least one nearby packet on a smaller central corner. -/
theorem FreqSecond.translate (h : FreqSecond d e Q) (hx : ‖x‖=1)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z)
    (ha : a ∈ freqB S x) (hea : e*a=a)
    (hfull : ∀ f, FreqCenterProj (freqB S x) f → z*f=f → f≠0 → f*a≠0)
    {ρ : ℝ} (hρ : 0<ρ)
    (hb : AzBand d.m (closedBall s ρ) (a x)) (hq : Q t ρ a)
    (hr : FreqJointPoint d Q z r 0) (hδ : 0<δ) :
    ∃ v w v' w' : ℝ, |v-s| ≤ ρ ∧ |w-t| ≤ ρ ∧
      |v'-(v+r)| ≤ δ+δ ∧ |w'-w| ≤ δ+δ ∧
      FreqJointPoint d Q e v w ∧ FreqJointPoint d Q e v' w' := by
  obtain ⟨c,hc,hzc,hcn,hcb,hcq⟩ := hr δ hδ
  obtain ⟨f,hf,hzf,hfn,hfull'⟩ := d.freq_overlap hx hz hc hzc hcn
  have hef : e*f=f := by rw [← hzf,← mul_assoc,hez]
  obtain ⟨v,w,hv,hw,hp⟩ := h.point hf hef (mul_mem hf.mem ha)
    (by rw [← mul_assoc,hf.sq]) (hfull f hf hzf hfn) hρ.le hρ.le
    (hf.band_cut hx hρ.le hb) (h.cut ha hea hf hq)
  obtain ⟨b,hb',hfb,hbn,hbb,hbq⟩ := hp δ hδ
  obtain ⟨l,hl⟩ := hfull' b hb' hfb hbn
  let C := d.m.U l*c*star (d.m.U l)
  have hC : C ∈ freqB S x := d.stable_conjugate l _ hc
  have heb : e*b=b := by rw [← hfb,← mul_assoc,hef]
  have hec : e*c=c := by rw [← hzc,← mul_assoc,hez]
  have hzC : z*C=C := by
    have he : z*d.m.U l=d.m.U l*z := by
      apply ContinuousLinearMap.ext
      intro w
      rw [mul_apply_eq_comp,mul_apply_eq_comp,hz.flow hx d]
    unfold C
    rw [← mul_assoc,← mul_assoc,he,mul_assoc (d.m.U l) z c,hzc]
  have heC : e*C=C := by rw [← hzC,← mul_assoc,hez]
  have hB : AzBand d.m (closedBall (v+r) (δ+δ)) ((b*C) x) :=
    azBandMove d.freq_system hδ.le hδ.le hb' hbb (freqBand_shift hcb l)
  have hQ : Q w (δ+δ) (b*C) := by
    simpa only [add_zero] using h.mul_band hb' heb hC heC hbq (h.shift hc hec hcq l)
  obtain ⟨v',w',hv',hw',hp'⟩ := h.point hf hef (mul_mem hb' hC)
    (by rw [← mul_assoc,hfb]) hl (by positivity) (by positivity) hB hQ
  exact ⟨v,w,v',w',hv,hw,hv',hw',hp.up hef,hp'.up hef⟩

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
variable {Q : ℝ → ℝ → (H →L[ℂ] H) → Prop}

theorem FreqSecond.no_mixed (h : FreqSecond d e Q) (hx : ‖x‖=1)
    (he : FreqCenterProj (freqB S x) e)
    (hphase : ∀ s t, FreqJointPoint d Q e s t → FreqLattice s t)
    (hp : FreqJointPoint d Q e s t) (hs : s≠0) (ht : t≠0) : False := by
  obtain ⟨ρ,hρ,hρs,hρt,hzero,hrig⟩ := freq_rectangles (hphase _ _ hp) hs ht
  obtain ⟨a,ha,hea,han,hb,hq⟩ := hp ρ hρ
  obtain ⟨z,hz,hez,hzn,hfull⟩ := d.freq_overlap hx he ha hea han
  have hfull' (f) (hf : FreqCenterProj (freqB S x) f) (hzf : z*f=f) (hfn : f≠0) : f*a≠0 := by
    obtain ⟨l,hl⟩ := hfull f hf.mem hzf hfn
    intro hh
    apply hl
    have he' : f*d.m.U l=d.m.U l*f := by
      apply ContinuousLinearMap.ext
      intro w
      rw [mul_apply_eq_comp,mul_apply_eq_comp,hf.flow hx d]
    rw [← mul_assoc,← mul_assoc,he',mul_assoc (d.m.U l) f a,hh,mul_zero,zero_mul]
  obtain ⟨q,hqn,hqr,hq'⟩ := h.axis hx hz hez (mul_mem hz.mem ha) (by rw [← mul_assoc,hz.sq])
    (hfull' z hz hz.sq hzn) hρ hρs (hz.band_cut hx hρ.le hb) (h.cut ha hea hz hq)
    (fun v w hv hw hh => hzero v w hv hw (hphase v w (hh.up hez)))
  obtain ⟨δ,hδ,hδρ,hδ'⟩ := freq_horizontal_gap hρ hρt hqn s
  obtain ⟨v,w,v',w',hv,hw,hv',hw',hp₁,hp₂⟩ :=
    h.translate hx hz hez ha hea hfull' hρ hb hq hq' hδ
  have hv₁ : |v'-s| ≤ 6*ρ := by
    rw [abs_le] at hqr hv hv' ⊢
    constructor <;> linarith
  have hw₁ : |w'-t| ≤ 6*ρ := by
    rw [abs_le] at hw hw' ⊢
    constructor <;> linarith
  exact hδ' v w v' w' hv hw hv' hw' hv₁
    ((hrig v' w' hv₁ hw₁ (hphase _ _ hp₂)).trans
      (hrig v w (by linarith) (by linarith) (hphase _ _ hp₁)).symm)

theorem FreqSecond.center (h : FreqSecond d e Q) (hx : ‖x‖=1)
    (he : FreqCenterProj (freqB S x) e)
    (hphase : ∀ s t, FreqJointPoint d Q e s t → FreqLattice s t)
    (ha : a ∈ freqB S x) (hea : e*a=a)
    (hu : 0≤u) (ht : u < |t|) (hq : Q t u a) :
    a ∈ commutantAlgebra (freqB S x) := by
  by_contra hn
  obtain ⟨_,_,v,w,_,hv,hw,hp⟩ := h.noncentral_point hx he he.sq ha hea hn
    isClosed_univ (freq_band_univ d _) hu hq (show (0:ℝ)<1 by norm_num)
  apply h.no_mixed hx he hphase hp hv
  intro hz
  rw [hz,zero_sub,abs_neg] at hw
  exact ht.not_ge hw

end PureSW
end
