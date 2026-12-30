import SWStart.FreqSecond

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem freq_band_filter_any (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    {I : Set ℝ} (hI : IsClosed I) (ha : a ∈ freqB S x) (hza : z*a=a)
    (h : AzBand d.m I (a x)) (hna : a≠0) :
    ∃ s ∈ I, ∀ δ : ℝ, 0<δ → ∃ g : AzTransfer,
      azFilter d.freq_system g a ∈ freqB S x ∧
      z*azFilter d.freq_system g a=azFilter d.freq_system g a ∧
      azFilter d.freq_system g a≠0 ∧
      AzBand d.m (closedBall s δ) (azFilter d.freq_system g a x) := by
  by_contra! hn
  apply freq_sep d ha hna
  let f := (1 : C(AzInterval,ℂ))
  apply d.F_injective
  suffices he' : d.m.ev (azRoot*f) (a x)=0 by
    rw [map_mul,d.m.root,mul_apply_eq_comp] at he'
    rw [map_zero]
    simpa only [f,map_one,one_apply_eq_self] using he'
  apply d.m.kill
  intro t ht
  by_cases hu : azTheta t.val ∈ I
  · have h₁ : -1 < t.val := lt_of_le_of_ne t.property.1 (by
      intro e;apply ht;simp [azRoot,e.symm])
    have h₂ : t.val < 1 := lt_of_le_of_ne t.property.2 (by
      intro e;apply ht;simp [azRoot,e])
    have ht' : |t.val|<1 := abs_lt.mpr ⟨h₁,h₂⟩
    obtain ⟨δ,hδ,hn'⟩ := hn _ hu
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
variable {Q : ℝ → ℝ → (H →L[ℂ] H) → Prop}

theorem freq_second_tight
    (hmono : ∀ {a t u t' u'}, a ∈ freqB S x → z*a=a → 0 ≤ u → 0 ≤ u' →
      closedBall t u ⊆ closedBall t' u' → Q t u a → Q t' u' a)
    (hn : ∀ δ : ℝ, 0<δ → ∃ w : ℝ, |w-t| ≤ u ∧
      ∃ b ∈ freqB S x, z*b=b ∧ b≠0 ∧ AzBand d.m (closedBall s δ) (b x) ∧ Q w δ b) :
    ∃ w : ℝ, |w-t| ≤ u ∧ FreqJointPoint d Q z s w := by
  let δ (n : ℕ) := 1 / ((n : ℝ)+1)
  have hd (n : ℕ) : 0<δ n := by unfold δ; positivity
  have h₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw hh using fun n => hn (δ n) (hd n)
  have hm (n : ℕ) : w n ∈ closedBall t u := by
    rw [mem_closedBall,Real.dist_eq]
    exact hw n
  obtain ⟨p,hp,φ,hφ,hφ'⟩ := (isCompact_closedBall t u).tendsto_subseq hm
  rw [mem_closedBall,Real.dist_eq] at hp
  refine ⟨p,hp,?_⟩
  intro ε hε
  have h₁ : ∀ᶠ n in atTop, δ (φ n)<ε/2 :=
    (h₀.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))
  have h₂ : ∀ᶠ n in atTop, dist (w (φ n)) p<ε/2 :=
    (Metric.tendsto_nhds.mp hφ' _ (half_pos hε))
  obtain ⟨n,hn,hn'⟩ := (h₁.and h₂).exists
  obtain ⟨a,ha,hza,han,hb,hq⟩ := hh (φ n)
  refine ⟨a,ha,hza,han,azBandMono d.m hb
    (closedBall_subset_closedBall (by linarith)),hmono ha hza (hd _).le hε.le ?_ hq⟩
  intro q hq'
  rw [mem_closedBall] at hq' ⊢
  exact (dist_triangle q (w (φ n)) p).trans (by linarith)

theorem freq_second_point (hx : ‖x‖=1)
    (hmono : ∀ {a t u t' u'}, a ∈ freqB S x → e*a=a → 0 ≤ u → 0 ≤ u' →
      closedBall t u ⊆ closedBall t' u' → Q t u a → Q t' u' a)
    (hfilter : ∀ {a t u}, a ∈ freqB S x → e*a=a → Q t u a →
      ∀ g : AzTransfer, Q t u (azFilter d.freq_system g a))
    (hnarrow : ∀ {a z s r t u}, FreqCenterProj (freqB S x) z → e*z=z → a ∈ freqB S x →
      z*a=a → a≠0 → 0 ≤ r → 0 ≤ u → AzBand d.m (closedBall s r) (a x) → Q t u a →
      ∀ δ : ℝ, 0<δ → ∃ w : ℝ, |w-t| ≤ u ∧ ∃ b ∈ freqB S x, z*b=b ∧ b≠0 ∧
        AzBand d.m (closedBall s r) (b x) ∧ Q w δ b)
    (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z)
    (ha : a ∈ freqB S x) (hza : z*a=a) (hne : a≠0) (_hr : 0≤r) (hu : 0≤u)
    (hb : AzBand d.m (closedBall s r) (a x)) (hq : Q t u a) :
    ∃ v w : ℝ, |v-s| ≤ r ∧ |w-t| ≤ u ∧ FreqJointPoint d Q z v w := by
  obtain ⟨v,hv,hv'⟩ := freq_band_filter_any hx hz isClosed_closedBall ha hza hb hne
  rw [mem_closedBall,Real.dist_eq] at hv
  have hs (b) (hzb : z*b=b) : e*b=b := by rw [← hzb,← mul_assoc,hez]
  have ht : ∀ δ : ℝ, 0<δ → ∃ w : ℝ, |w-t| ≤ u ∧ ∃ b ∈ freqB S x,
      z*b=b ∧ b≠0 ∧ AzBand d.m (closedBall v δ) (b x) ∧ Q w δ b := by
    intro δ hδ
    obtain ⟨g,hg,hzg,hgn,hb'⟩ := hv' δ hδ
    exact hnarrow hz hez hg hzg hgn hδ.le hu hb' (hfilter ha (hs _ hza) hq g) δ hδ
  obtain ⟨w,hw,hp⟩ := freq_second_tight (d:=d) (z:=z) (Q:=Q)
    (s:=v) (t:=t) (u:=u) (fun hb hzb => hmono hb (hs _ hzb)) ht
  exact ⟨v,w,hv,hw,hp⟩

end PureSW
end
