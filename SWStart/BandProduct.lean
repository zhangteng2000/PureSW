import SWStart.SpectralWindow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandCover (m : AzCalculus D F) {J : Set ℝ} {y : H} (T : H →L[ℂ] H)
    (hJ : IsCompact J) (hy : AzBand m J y)
    (hh : ∀ u ∈ J, ∃ V ∈ 𝓝[J] u, ∃ f : C(AzInterval,ℂ),
      T * m.ev f = 0 ∧ ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ V → f t = 1) :
    T y = 0 := by
  let P := fun V : Set ℝ => ∃ f : C(AzInterval,ℂ), T*m.ev f = T ∧
    ∀ t : AzInterval, |t.val| < 1 → azTheta t.val ∈ V → f t = 0
  have hp : P J := by
    refine hJ.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨1,by rw [map_one,mul_one],fun _ _ h => h.elim⟩
    · rintro A B h ⟨f,hf,hf'⟩
      exact ⟨f,hf,fun t ht ht' => hf' t ht (h ht')⟩
    · rintro A B ⟨f,hf,hf'⟩ ⟨g,hg,hg'⟩
      refine ⟨f*g,by rw [map_mul,← mul_assoc,hf,hg],?_⟩
      intro t ht hu
      change f t * g t = 0
      rcases hu with hu|hu
      · rw [hf' t ht hu,zero_mul]
      · rw [hg' t ht hu,mul_zero]
    · intro u hu
      obtain ⟨V,hV,f,hf,hf'⟩ := hh u hu
      refine ⟨V,hV,1-f,by rw [map_sub,map_one,mul_sub,mul_one,hf,sub_zero],?_⟩
      intro t ht ht'
      change 1 - f t = 0
      rw [hf' t ht ht',sub_self]
  obtain ⟨f,hf,hf'⟩ := hp
  rw [← hf,mul_apply_eq_comp,hy f hf',map_zero]

theorem azFilterCompress (d : AzSystem m R x) (g : AzTransfer)
    (a : H →L[ℂ] H) (u v : C(AzInterval,ℂ)) :
    azFilter d g (m.ev u * a * m.ev v) = m.ev u * azFilter d g a * m.ev v := by
  apply ContinuousLinearMap.ext
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,azFilterApply,azFilterApply,
    ← (m.ev u).integral_comp_comm (azFilterInt d g a (m.ev v y))]
  apply MeasureTheory.integral_congr_ae
  apply MeasureTheory.ae_of_all
  intro t
  simp only [map_smul,mul_apply_eq_comp]
  have h₁ := DFunLike.congr_fun (m.comm d.dense (-t) v).eq y
  have h₂ := DFunLike.congr_fun (m.comm d.dense t u).eq (a (m.U (-t) (m.ev v y)))
  simp only [mul_apply_eq_comp] at h₁ h₂
  rw [← h₁,h₂]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open MeasureTheory

def azOsc (δ t : ℝ) : ℝ := min 2 (4*δ*|t|)

theorem azOscNonneg {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) : 0 ≤ azOsc δ t := by
  unfold azOsc
  positivity

theorem azCharNeg (u t : ℝ) : azChar u (-t) = azChar (-u) t := by
  simp [azChar]

theorem azCharDiff {δ β u : ℝ} (hu : |u-β| ≤ 2*δ) (t : ℝ) :
    ‖azChar u (-t) - azChar (-β) t‖ ≤ azOsc δ t := by
  unfold azOsc
  apply le_min
  · exact (norm_sub_le _ _).trans (by rw [azCharNorm,azCharNorm]; norm_num)
  have h : ‖azChar u (-t) - azChar (-β) t‖ =
      ‖azChar (β-u) t - 1‖ := by
    rw [azCharNeg,← one_mul (‖azChar (-u) t - azChar (-β) t‖),
      ← azCharNorm β t,← norm_mul,mul_sub,azCharAdd,azCharAdd,add_neg_cancel,
      sub_eq_add_neg]
    simp [azChar,sub_eq_add_neg]
  rw [h]
  by_cases h₁ : ‖(((β-u)*t:ℝ):ℂ) * Complex.I‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h₁).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_sub_comm]
    nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg t)]
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_sub_comm] at h₁
    apply (norm_sub_le _ _).trans
    rw [azCharNorm,norm_one]
    nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg t)]

theorem azOscInt (g : AzTransfer) (δ : ℝ) (hd : 0 ≤ δ) :
    Integrable (fun t => ‖g.w t‖ * azOsc δ t) := by
  have hc : Continuous (azOsc δ) := by unfold azOsc; fun_prop
  apply g.int.norm.mul_bdd hc.aestronglyMeasurable (c := 2)
  apply ae_of_all
  intro t
  rw [Real.norm_of_nonneg (azOscNonneg hd _)]
  exact min_le_left _ _

theorem azOscSmall (g : AzTransfer) :
    ∃ δ : ℝ, 0 < δ ∧ (∫ t, ‖g.w t‖ * azOsc δ t) < 1 := by
  have ht : Tendsto (fun δ => ∫ t, ‖g.w t‖ * azOsc δ t) (𝓝[>] 0) (𝓝 0) := by
    have hlim (t : ℝ) : Tendsto (fun δ => ‖g.w t‖ * azOsc δ t) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ => ‖g.w t‖ * azOsc δ t) := by unfold azOsc; fun_prop
      simpa [azOsc] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    nth_rw 3 [← integral_zero ℝ ℝ (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g.w t‖ * 2)
      _ _ (g.int.norm.mul_const 2) (ae_of_all _ hlim)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (azOscInt g δ (le_of_lt hδ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      apply ae_of_all
      intro t
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (azOscNonneg (le_of_lt hδ) _))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

def azModulate (g : AzMask) (t : ℝ) : AzMask where
  f u := azChar u t * g.f u
  cont := (show Continuous (fun u => azChar u t) by unfold azChar; fun_prop).mul g.cont
  support := by
    obtain ⟨M,hM,hg⟩ := g.support
    exact ⟨M,hM,fun u hu => by rw [hg _ hu,mul_zero]⟩

theorem azModulateEv (m : AzCalculus D F) (g : AzMask) (t : ℝ) :
    m.U t * m.ev (azLift g) = m.ev (azLift (azModulate g t)) := by
  apply m.mul_phase
  intro u
  by_cases hu : |u.val| < 1
  · rw [azLiftApply _ u hu,azLiftApply _ u hu,← azCharPhase]
    rfl
  · change azLiftFn _ _ = _ * azLiftFn _ _
    rw [azLiftFn,azLiftFn,if_neg hu,if_neg hu,mul_zero]

theorem azPhaseNorm (m : AzCalculus D F) (hF : DenseRange F) {δ β : ℝ} (hd : 0 < δ) (t : ℝ)
    {f : C(AzInterval,ℂ)} (hs : ∀ z : AzInterval, |z.val| < 1 →
      azTheta z.val ∉ Metric.closedBall β δ → f z = 0)
    (he : ∀ z : AzInterval, ¬ |z.val| < 1 → f z = 0)
    {T : H →L[ℂ] H} {L : H →L[ℂ] H} (ht : T = L * m.ev f)
    (v : H) :
    ‖T (m.U (-t) v) - azChar (-β) t • T v‖ ≤ ‖T‖ * (azOsc δ t * ‖v‖) := by
  have hd' : δ < 2*δ := by linarith
  let g := (azFlat β δ (2*δ) hd.le hd').toAzMask
  have hf : f * azLift g = f := by
    apply ContinuousMap.ext
    intro z
    change f z * azLift g z = f z
    by_cases hz : |z.val| < 1
    · by_cases hw : azTheta z.val ∈ Metric.closedBall β δ
      · rw [azLiftApply g z hz]
        change f z * (azFlat β δ (2*δ) hd.le hd').f (azTheta z.val) = f z
        rw [azFlatOne β hd.le hd' _ hw,mul_one]
      · rw [hs z hz hw,zero_mul]
    · rw [he z hz,zero_mul]
  have hfix : T * m.ev (azLift g) = T := by
    rw [ht,mul_assoc,← map_mul,hf]
  have hb : ‖azLift (azModulate g (-t)) - azChar (-β) t • azLift g‖ ≤ azOsc δ t := by
    apply (ContinuousMap.norm_le _ (azOscNonneg hd.le _)).mpr
    intro z
    change ‖azLift (azModulate g (-t)) z - azChar (-β) t * azLift g z‖ ≤ _
    by_cases hz : |z.val| < 1
    · rw [azLiftApply _ z hz,azLiftApply _ z hz]
      change ‖azChar (azTheta z.val) (-t) * g.f (azTheta z.val) -
        azChar (-β) t * g.f (azTheta z.val)‖ ≤ _
      rw [← sub_mul,norm_mul]
      by_cases hw : azTheta z.val ∈ Metric.closedBall β (2*δ)
      · rw [Metric.mem_closedBall,Real.dist_eq] at hw
        exact (mul_le_of_le_one_right (norm_nonneg _) (azFlatBound β hd.le hd' _)).trans
          (azCharDiff hw t)
      · unfold g
        rw [azFlatZero β hd.le hd' _ hw,norm_zero,mul_zero]
        exact azOscNonneg hd.le _
    · change ‖azLiftFn _ _ - _ * azLiftFn _ _‖ ≤ _
      rw [azLiftFn,azLiftFn,if_neg hz,if_neg hz,mul_zero,sub_zero,norm_zero]
      exact azOscNonneg hd.le _
  have ho := (NonUnitalStarAlgHom.norm_apply_le m.ev _).trans hb
  rw [map_sub,map_smul,← azModulateEv] at ho
  have hw := (T.le_opNorm ((m.U (-t) * m.ev (azLift g) -
    azChar (-β) t • m.ev (azLift g)) v)).trans (mul_le_mul_of_nonneg_left
    (((m.U (-t) * m.ev (azLift g) - azChar (-β) t • m.ev (azLift g)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ho (norm_nonneg _))) (norm_nonneg _))
  rw [← mul_apply_eq_comp T,mul_sub,mul_smul_comm,
    (m.comm hF (-t) (azLift g)).eq,← mul_assoc,hfix] at hw
  exact hw

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

open MeasureTheory

theorem azShiftZero (d : AzSystem m R x) (g : AzTransfer) (β : ℝ)
    {δ : ℝ} (hd : 0 < δ) (he : (∫ t, ‖g.w t‖ * azOsc δ t) < 1)
    {T : H →L[ℂ] H} (hT : azFilter d g T = T)
    (hzero : m.ev (azLift (azTranslate g β).toAzMask) * T = 0)
    (hosc : ∀ t v, ‖T (m.U (-t) v) - azChar (-β) t • T v‖ ≤
      ‖T‖ * (azOsc δ t * ‖v‖)) : T = 0 := by
  let K := ∫ t, ‖g.w t‖ * azOsc δ t
  have hk : 0 ≤ K := integral_nonneg (fun t => mul_nonneg (norm_nonneg _) (azOscNonneg hd.le _))
  have hb : ‖T‖ ≤ K * ‖T‖ := by
    apply T.opNorm_le_bound (mul_nonneg hk (norm_nonneg _))
    intro v
    have h1 : T v = ∫ t, g.w t • m.U t (T (m.U (-t) v)) :=
      (DFunLike.congr_fun hT.symm v).trans (azFilterApply d g T v)
    have h2 : (∫ t, (azTranslate g β).w t • m.U t (T v)) = 0 := by
      rw [azAvgAction m d.dense,← mul_apply_eq_comp,hzero,zero_apply]
    have hint : Integrable (fun t => (azTranslate g β).w t • m.U t (T v)) :=
      azAvgInt (azTranslate g β) (azUnitaryFamily m d.dense) (T v)
    rw [h1,← sub_zero (∫ t, g.w t • m.U t (T (m.U (-t) v))),← h2,
      ← integral_sub (azFilterInt d g T v) hint]
    apply (norm_integral_le_of_norm_le ((azOscInt g δ hd.le).mul_const (‖T‖ * ‖v‖)) _).trans_eq
    · rw [integral_mul_const,mul_assoc]
    · apply ae_of_all
      intro t
      change ‖g.w t • m.U t (T (m.U (-t) v)) -
        (g.w t * azChar (-β) t) • m.U t (T v)‖ ≤ _
      rw [mul_smul,← smul_sub,← map_smul,← map_sub,norm_smul,unitary_preserves_norm
        (m.unitary t)]
      exact (mul_le_mul_of_nonneg_left (hosc t v) (norm_nonneg _)).trans_eq (by ring)
  by_contra hn
  exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) he)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azFilteredDisjoint (d : AzSystem m R x) (g : AzTransfer)
    {A : H →L[ℂ] H} (hA : azFilter d g A = A)
    {J : Set ℝ} (hJ : IsCompact J) {y : H} (hy : AzBand m J y)
    (f : C(AzInterval,ℂ))
    (h : ∀ β ∈ J, ∀ z : AzInterval, |z.val| < 1 → g.f (azTheta z.val - β) * f z = 0) :
    m.ev f (A y) = 0 := by
  obtain ⟨δ,hδ,he⟩ := azOscSmall g
  rw [← mul_apply_eq_comp]
  apply azBandCover m _ hJ hy
  intro β hβ
  have hh : 0 ≤ δ/2 := by positivity
  have hh' : δ/2 < δ := by linarith
  let w := azFlat β (δ/2) δ hh hh'
  let v := azLift w.toAzMask
  refine ⟨Metric.closedBall β (δ/2),nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds _ (by positivity)),v,?_,?_⟩
  · apply azShiftZero d g β hδ he
    · rw [azFilterCompress d g A f v,hA]
    · have hv : azLift (azTranslate g β).toAzMask * f = 0 := by
        apply ContinuousMap.ext
        intro z
        change azLiftFn (azTranslate g β).toAzMask z * f z = 0
        rw [azLiftFn]
        split
        · next hz => exact h β hβ z hz
        · rw [zero_mul]
      rw [← mul_assoc,← mul_assoc,← map_mul,hv,map_zero,zero_mul,zero_mul]
    · intro t y
      apply azPhaseNorm m d.dense hδ t (f := v) _ _ (L := m.ev f * A) rfl
      · intro z hz hz'
        exact (azLiftApply _ z hz).trans (azFlatZero β hh hh' _ hz')
      · intro z hz
        exact if_neg hz
  · intro z hz hz'
    exact (azLiftApply _ z hz).trans (azFlatOne β hh hh' _ hz')

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandMove (d : AzSystem m R x) {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : H →L[ℂ] H} (hA : A ∈ R)
    (h : AzBand m (Metric.closedBall u a) (A x))
    {y : H} (hy : AzBand m (Metric.closedBall v b) y) :
    AzBand m (Metric.closedBall (u+v) (a+b)) (A y) := by
  apply azBandTight m (add_nonneg ha hb)
  intro δ hδ f hf
  have hd : a < a+δ := by linarith
  let g := azFlat u a (a+δ) ha hd
  have he : azFilter d g A = A := azFilterFix d g hA h (azFlatOne u ha hd)
  apply azFilteredDisjoint d g he (isCompact_closedBall _ _) hy f
  intro β hβ t ht
  by_cases hw : azTheta t.val - β ∈ Metric.closedBall u (a+δ)
  · have hv : azTheta t.val ∈ Metric.closedBall (u+v) (a+b+δ) := by
      rw [Metric.mem_closedBall,Real.dist_eq] at hβ hw ⊢
      rw [show azTheta t.val - (u+v) = (azTheta t.val - β - u) + (β-v) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hw hβ).trans_eq (by ring))
    rw [hf t ht hv,mul_zero]
  · rw [show g.f (azTheta t.val - β) = 0 from azFlatZero u ha hd _ hw,zero_mul]

theorem azBandMul (d : AzSystem m R x) {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : H →L[ℂ] H} (hA : A ∈ R)
    (h : AzBand m (Metric.closedBall u a) (A x))
    (hy : AzBand m (Metric.closedBall v b) (B x)) :
    AzBand m (Metric.closedBall (u+v) (a+b)) ((A*B) x) :=
  azBandMove d ha hb hA h hy

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azBandIcc {a b : ℝ} :
    Set.Icc a b = Metric.closedBall ((a+b)/2) ((b-a)/2) := by
  ext t
  rw [Set.mem_Icc,Metric.mem_closedBall,Real.dist_eq,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem azBandMulIcc (d : AzSystem m R x) {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    {A B : H →L[ℂ] H} (hA : A ∈ R)
    (h : AzBand m (Set.Icc a b) (A x))
    (hy : AzBand m (Set.Icc c e) (B x)) :
    AzBand m (Set.Icc (a+c) (b+e)) ((A*B) x) := by
  rw [azBandIcc] at h hy ⊢
  rw [show (a+c+(b+e))/2 = (a+b)/2 + (c+e)/2 by ring,
    show (b+e-(a+c))/2 = (b-a)/2 + (e-c)/2 by ring]
  exact azBandMul d (by linarith) (by linarith) hA h hy

theorem azBandStarIcc (d : AzSystem m R x) {a b : ℝ} (hab : a ≤ b)
    {A : H →L[ℂ] H} (hA : A ∈ R)
    (h : AzBand m (Set.Icc a b) (A x)) :
    AzBand m (Set.Icc (-b) (-a)) (star A x) := by
  rw [azBandIcc] at h ⊢
  rw [show (-b + -a)/2 = -((a+b)/2) by ring,show (-a - -b)/2 = (b-a)/2 by ring]
  exact azBandStar d (by linarith) hA h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azFlatNorm (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ‖azLift (azFlat c a b ha hab).toAzMask‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  change ‖azLiftFn _ t‖ ≤ 1
  rw [azLiftFn]
  split
  · exact azFlatBound _ ha hab _
  · simp

theorem azVectorCompact (m : AzCalculus D F) (y : H) {ε : ℝ} (he : 0 < ε) :
    ∃ z : H, ‖y-z‖ < ε ∧ ∃ a : ℝ, 0 < a ∧ AzBand m (Metric.closedBall 0 a) z := by
  obtain ⟨z,⟨ρ,f,v,_,hρ,hf,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp (m.dense y) ε he
  let K := {t : AzInterval | |t.val| ≤ ρ}
  have hk : IsCompact K := (isClosed_le (show Continuous (fun t : AzInterval => |t.val|) by
    fun_prop) continuous_const).isCompact
  have hc : ContinuousOn (fun t : AzInterval => azTheta t.val) K := by
    intro t ht
    exact ((azThetaCont (lt_of_le_of_lt ht hρ)).comp
      (f := fun u : AzInterval => u.val) continuous_subtype_val.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨m.ev f v,by simpa only [dist_eq_norm] using hz,|M|+1,by positivity,?_⟩
  intro g hg
  have h : g*f = 0 := by
    apply ContinuousMap.ext
    intro t
    change g t * f t = 0
    by_cases ht : |t.val| ≤ ρ
    · have hv : azTheta t.val ∈ Metric.closedBall 0 (|M|+1) := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (hM t ht).trans (by linarith [le_abs_self M])
      rw [hg t (ht.trans_lt hρ) hv,zero_mul]
    · rw [hf t (not_le.mp ht),mul_zero]
  rw [← mul_apply_eq_comp,← map_mul,h,map_zero,zero_apply]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azFlatAdjoint (d : AzSystem m R x) (A : H →L[ℂ] H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    star (azFilter d (azFlat 0 a b ha hab) A) =
      azFilter d (azFlat 0 a b ha hab) (star A) := by
  rw [azFilterAdjoint]
  apply ContinuousLinearMap.ext
  intro y
  rw [azFilterApply,azFilterApply]
  apply MeasureTheory.integral_congr_ae
  apply MeasureTheory.ae_of_all
  intro t
  have he : star ((azFlat 0 a b ha hab).w t) = (azFlat 0 a b ha hab).w t := by
    change star (((((b-a)*azSincMass:ℝ):ℂ)⁻¹ *
      ((azSinc b t:ℂ)-(azSinc a t:ℂ))) * azChar (-0) t) =
      ((((b-a)*azSincMass:ℝ):ℂ)⁻¹ * ((azSinc b t:ℂ)-(azSinc a t:ℂ))) * azChar (-0) t
    rw [show azChar (-0) t = 1 by simp [azChar],mul_one,
      Complex.star_def,map_mul,map_inv₀,map_sub,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.conj_ofReal]
  exact congrArg (fun c : ℂ => c • m.U t (star A (m.U (-t) y))) he

theorem azFlatNear (d : AzSystem m R x) (A : H →L[ℂ] H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {y : H}
    (hy : AzBand m (Metric.closedBall 0 a) y) :
    ‖azFilter d (azFlat 0 a b ha hab) A x - A x‖ ≤ 2 * ‖A x - y‖ := by
  let f := azLift (azFlat 0 a b ha hab).toAzMask
  have he : m.ev f y = y := azBandFix m hy (fun t ht h =>
    (azLiftApply _ t ht).trans (azFlatOne 0 ha hab _ h))
  have hn : ‖m.ev f‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le m.ev f).trans
    (azFlatNorm 0 ha hab)
  rw [azFilterAt]
  calc
    _ = ‖m.ev f (A x - y) - (A x - y)‖ := by rw [map_sub,he,sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * ‖A x - y‖ := by
      rw [two_mul]
      exact add_le_add_left (((m.ev f).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)) _

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

theorem azCompactApprox (d : AzSystem m R x) {A : H →L[ℂ] H} (hA : A ∈ R)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ B ∈ R, ∃ b : ℝ, 0 < b ∧ AzBand m (Metric.closedBall 0 b) (B x) ∧
      AzBand m (Metric.closedBall 0 b) (star B x) ∧ ‖B‖ ≤ (1+η)*‖A‖ ∧
      ‖B x - A x‖ < ε ∧ ‖star B x - star A x‖ < ε := by
  obtain ⟨y,hy,a₁,ha₁,hy'⟩ := azVectorCompact m (A x) (half_pos hε)
  obtain ⟨z,hz,a₂,ha₂,hz'⟩ := azVectorCompact m (star A x) (half_pos hε)
  let a := max a₁ a₂
  have ha : 0 < a := ha₁.trans_le (le_max_left _ _)
  let b := a + 2*a/η
  have hab : a < b := lt_add_of_pos_right _ (by positivity)
  let g := azFlat 0 a b ha.le hab
  have hn : (∫ t, ‖g.w t‖) ≤ 1+η := by
    unfold g azFlat
    rw [azTranslateNorm]
    apply (azWindowNorm ha.le hab).trans
    rw [div_le_iff₀ (sub_pos.mpr hab)]
    unfold b
    exact le_of_eq (by field_simp <;> ring)
  refine ⟨azFilter d g A,azFilterMem d g hA,b,ha.trans hab,
    azFilterBand d g A (azFlatZero 0 ha.le hab),?_,
    (azFilterNorm d g A).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)),?_,?_⟩
  · unfold g
    rw [azFlatAdjoint]
    exact azFilterBand d _ _ (azFlatZero 0 ha.le hab)
  · have h1 := azFlatNear d A ha.le hab
      (azBandMono m hy' (Metric.closedBall_subset_closedBall (le_max_left a₁ a₂)))
    exact h1.trans_lt (by linarith)
  · unfold g
    rw [azFlatAdjoint]
    have h1 := azFlatNear d (star A) ha.le hab
      (azBandMono m hz' (Metric.closedBall_subset_closedBall (le_max_right a₁ a₂)))
    exact h1.trans_lt (by linarith)

end PureSW
end
