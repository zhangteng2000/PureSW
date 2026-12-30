import SWStart.Wave

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azFunc (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : C(AzInterval,ℂ) :=
  ⟨fun t => azFactor z t.val * (azFraction z t.val)^n, by
    have hne (t : AzInterval) : 1-z*t.val ≠ 0 := azNonzero hz (abs_le.mpr t.property)
    unfold azFactor azFraction
    exact (Continuous.div (by fun_prop) (by fun_prop) hne).mul
      ((Continuous.div (by fun_prop) (by fun_prop) hne).pow n)⟩

theorem azFuncZero {z : ℂ} (hz : ‖z‖ < 1) :
    azFunc 0 hz * (1-z • azCoord) = azRoot := by
  apply ContinuousMap.ext
  intro t
  change azFactor z t.val * (azFraction z t.val)^0 * (1-z*t.val) =
    (Real.sqrt (1-t.val^2) : ℂ)
  rw [pow_zero,mul_one,azFactor,div_mul_cancel₀ _ (azNonzero hz (abs_le.mpr t.property))]

theorem azFuncSucc (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    azFunc (n+1) hz * (1-z • azCoord) = azFunc n hz * (z • 1 - azCoord) := by
  apply ContinuousMap.ext
  intro t
  change azFactor z t.val * (azFraction z t.val)^(n+1) * (1-z*t.val) =
    azFactor z t.val * (azFraction z t.val)^n * (z*1-t.val)
  rw [pow_succ,mul_one,mul_assoc,mul_assoc,azFraction,
    div_mul_cancel₀ _ (azNonzero hz (abs_le.mpr t.property)),mul_assoc]

theorem azRowGenEval (p : AzPair D F) (c : AzCalculus D F) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) : azRowGen D F n z = c.ev (azFunc n hz) := by
  have hd : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact le_of_sq_le_sq (le_of_add_le_of_nonneg_left
      (azEnergy p.dstar p.fstar p.defect x).le (sq_nonneg _)) (norm_nonneg _)
  have hu : IsUnit (1-z • D) := isUnit_one_sub_of_norm_lt_one (by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hz)
  induction n with
  | zero =>
    apply hu.mul_right_cancel
    have h := congrArg c.ev (azFuncZero hz)
    rw [map_mul,map_sub,map_one,map_smul,c.coord,c.root] at h
    exact (azRowGenZero p hz).trans h.symm
  | succ n ih =>
    apply hu.mul_right_cancel
    have h := congrArg c.ev (azFuncSucc n hz)
    rw [map_mul,map_sub,map_one,map_smul,c.coord,map_mul,map_sub,map_smul,map_one,c.coord] at h
    rw [azRowGenSucc p n hz,ih,h]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def azBlend (a : ℕ → ℂ) (u : ℕ → E) : E := ∑' n, a n • u n

theorem azBlendSummable {a : ℕ → ℂ} (ha : Summable a)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    Summable (fun n => ‖a n • u n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (ha.norm.mul_right C)
  intro n
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)

theorem azBlendSum {a : ℕ → ℂ} (ha : Summable a)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    HasSum (fun n => a n • u n) (azBlend a u) :=
  (azBlendSummable ha hu).of_norm.hasSum

theorem azBlendBound {a : ℕ → ℂ} (ha : Summable a)
    {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ 1) :
    ‖azBlend a u‖ ≤ ∑' n, ‖a n‖ := by
  have ht := azBlendSummable ha hu
  refine (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum ?_ ha.norm)
  intro n
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu n)

theorem azFlip {a : ℕ → ℂ} (ha : Summable a)
    {u : ℕ → ℕ → E} (hu : ∀ n k, ‖u n k‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, z^k • azBlend a (fun n => u n k)) =
      ∑' n, a n • ∑' k : ℕ, z^k • u n k := by
  let v := fun n k : ℕ => a n • z^k • u n k
  have hg := summable_geometric_of_norm_lt_one hz
  have h : Summable (Function.uncurry v) := by
    apply Summable.of_norm_bounded (ha.norm.mul_of_nonneg hg.norm
      (fun n => norm_nonneg _) (fun k => norm_nonneg _))
    rintro ⟨n,k⟩
    change ‖a n • z^k • u n k‖ ≤ ‖a n‖ * ‖z^k‖
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hu n k))
      (norm_nonneg _)
  calc
    _ = ∑' k, ∑' n, v n k := by
      apply tsum_congr
      intro k
      have ht := (azBlendSum ha (fun n => hu n k)).const_smul (z^k)
      rw [← ht.tsum_eq]
      apply tsum_congr
      intro n
      exact smul_comm _ _ _
    _ = ∑' n, ∑' k, v n k := h.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro n
      exact ((azBlendSum hg (hu n)).const_smul (a n)).tsum_eq

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azWeight (s r : ℝ) (n : ℕ) : ℂ := (r:ℂ)^n * azCoef (azWave s) n

theorem azWeightSum (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (azWeight s r) := by
  have h : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr] using hr'
  exact (azCoefSum (azWaveDiff s) h).summable

theorem azWeightValue (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => azWeight s r n * z^n) (azWave s (r*z)) := by
  have h : ‖(r:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hz).trans_lt hr'
  convert azCoefSum (azWaveDiff s) h using 1
  funext n
  rw [azWeight,mul_pow,smul_eq_mul]
  ring

def azSymbol (s r : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : C(AzInterval,ℂ) :=
  azBlend (azWeight s r) (fun n => azFunc n hz)

theorem azFuncNorm (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖azFunc n hz‖ ≤ ‖azFunc 0 hz‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  refine le_trans ?_ ((azFunc 0 hz).norm_coe_le_norm t)
  change ‖azFactor z t.val * (azFraction z t.val)^n‖ ≤
    ‖azFactor z t.val * (azFraction z t.val)^0‖
  rw [pow_zero,mul_one,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (azFractionBound hz (abs_le.mpr t.property)))

theorem azSymbolApply (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ < 1) (t : AzInterval) :
    azSymbol s r hz t = azFactor z t.val * azWave s (r * azFraction z t.val) := by
  have hv := azWeightValue s hr hr' (azFractionBound hz (t := t.val) (abs_le.mpr t.property))
  have ha := azBlendSum (azWeightSum s hr hr') (fun n => azFuncNorm n hz)
  unfold azSymbol azBlend
  rw [← ContinuousMap.tsum_apply ha.summable t,← (hv.mul_left (azFactor z t.val)).tsum_eq]
  apply tsum_congr
  intro n
  change azWeight s r n * (azFactor z t.val * azFraction z t.val ^ n) =
    azFactor z t.val * (azWeight s r n * azFraction z t.val ^ n)
  exact mul_left_comm _ _ _

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azWeightedRow (D F : H →L[ℂ] H) (s r : ℝ) (k : ℕ) : H →L[ℂ] H :=
  azBlend (azWeight s r) (fun n => azRow D F n k)

def azWeightedGen (D F : H →L[ℂ] H) (s r : ℝ) : ℂ → H →L[ℂ] H :=
  (azTaylor (azWeightedRow D F s r)).sum

theorem azWeightedBound (p : AzPair D F) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (k : ℕ) : ‖azWeightedRow D F s r k‖ ≤ ∑' n, ‖azWeight s r n‖ :=
  azBlendBound (azWeightSum s hr hr') (fun n => azRowNorm p n k)

theorem azWeightedEval (p : AzPair D F) (c : AzCalculus D F) (s : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    azWeightedGen D F s r z = c.ev (azSymbol s r hz) := by
  have hh : Continuous c.ev := by
    have h : Continuous c.ev.toAlgHom.toLinearMap :=
      (c.ev.toAlgHom.toLinearMap.mkContinuous 1 (by
        intro x
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le c.ev x)).continuous
    exact h
  have ha := azWeightSum s hr hr'
  have hb := azBlendSum ha (fun n => azFuncNorm n hz)
  have he := hb.map c.ev hh
  unfold azWeightedGen
  rw [← (azTaylorSum (azWeightedBound p s hr hr') hz).tsum_eq]
  unfold azWeightedRow
  rw [azFlip ha (azRowNorm p) hz]
  unfold azSymbol
  rw [← he.tsum_eq]
  apply tsum_congr
  intro n
  rw [(azRowGenSum p n hz).tsum_eq,azRowGenEval p c n hz,Function.comp_apply,map_smul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

theorem azTaylorDiff {u : ℕ → E} {M : ℝ} (hu : ∀ k, ‖u k‖ ≤ M) :
    DifferentiableOn ℂ (azTaylor u).sum (Metric.ball 0 1) := by
  intro z hz
  have ha := ((azTaylor u).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (azTaylorRadius hu))).analyticOnNhd
  have he : z ∈ Metric.eball 0 (azTaylor u).radius := by
    rw [Metric.mem_eball,edist_dist]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hz) (azTaylorRadius hu)
  exact (ha z he).differentiableAt.differentiableWithinAt

theorem azCoefTaylor {u : ℕ → E} {M : ℝ} (hu : ∀ k, ‖u k‖ ≤ M) (k : ℕ) :
    azCoef (azTaylor u).sum k = u k := by
  have ha := azAnalyticAt (azTaylorDiff hu) (R := 1/2) (by norm_num) (by norm_num)
  have hb := ((azTaylor u).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (azTaylorRadius hu))).hasFPowerSeriesAt
  unfold azCoef
  rw [ha.eq_formalMultilinearSeries hb]
  simp only [azTaylor,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const_one,one_smul]

theorem azCoefLin {f : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    (L : E →L[ℂ] K) (k : ℕ) : azCoef (L ∘ f) k = L (azCoef f k) := by
  have hc : DifferentiableOn ℂ (L ∘ f) (Metric.ball 0 1) :=
    L.differentiable.comp_differentiableOn h
  have ha := azAnalyticAt hc (R := 1/2) (by norm_num) (by norm_num)
  have hb := azAnalyticAt h (R := 1/2) (by norm_num) (by norm_num)
  obtain ⟨r,hr⟩ := hb
  unfold azCoef
  rw [ha.eq_formalMultilinearSeries (L.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt]
  rfl

theorem azCoefSub {f g : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    azCoef (f-g) k = azCoef f k - azCoef g k := by
  have ha := azAnalyticAt (h.sub hg) (R := 1/2) (by norm_num) (by norm_num)
  have hb := azAnalyticAt h (R := 1/2) (by norm_num) (by norm_num)
  have hc := azAnalyticAt hg (R := 1/2) (by norm_num) (by norm_num)
  unfold azCoef
  rw [ha.eq_formalMultilinearSeries (hb.sub hc)]
  rfl

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azMajor (s R : ℝ) := Real.sqrt (Real.exp (|s| * (2*Real.pi)) / (1-R^2))

theorem azSymbolBound (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖azSymbol s r hz‖ ≤ azMajor s ‖z‖ := by
  apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
  intro t
  rw [azSymbolApply s hr hr',norm_mul]
  let w := azFraction z t.val
  have hw : ‖w‖ ≤ 1 := azFractionBound hz (abs_le.mpr t.property)
  have hw' : ‖(r:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_left (norm_nonneg _) hr'.le
  have hw'' : ‖(r:ℂ)*w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hw).trans_lt hr'
  have he := azWaveBound s hw''
  have hb : 1-‖w‖^2 ≤ 1-‖(r:ℂ)*w‖^2 := by
    nlinarith [norm_nonneg ((r:ℂ)*w)]
  have hu := (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans he
  have hz' : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hz',mul_pow,mul_comm _ (1-‖z‖^2),← mul_assoc,
    ← azFractionEnergy hz (abs_le.mpr t.property)]
  exact hu

theorem azWeightedBoundR (p : AzPair D F) (c : AzCalculus D F) (s : ℝ)
    {r R : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hR : 0 < R) (hR' : R < 1)
    (k : ℕ) : ‖azWeightedRow D F s r k‖ ≤ azMajor s R * R⁻¹^k := by
  have hd := azWeightedBound p s hr hr'
  rw [← azCoefTaylor hd]
  apply azCauchy (azTaylorDiff hd) hR hR'
  intro z hz
  have h := hz.trans_lt hR'
  change ‖azWeightedGen D F s r z‖ ≤ _
  rw [azWeightedEval p c s hr hr' h,← hz]
  exact (NonUnitalStarAlgHom.norm_apply_le c.ev _).trans (azSymbolBound s hr hr' h)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def azKernel (s : ℝ) (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  azFactor z t * azWave s (r * azFraction z t)

set_option maxHeartbeats 450000 in
theorem azKernelCont (s : ℝ) {z : ℂ} {t : ℝ} (hz : ‖z‖ < 1) (ht : |t| < 1) :
    ContinuousAt (fun x : ℝ × ℂ × ℝ =>
      azKernel s x.1 x.2.1 x.2.2 - azKernel s 1 x.2.1 x.2.2) (1,z,t) := by
  have h0 := azNonzero hz ht.le
  have h1 : ContinuousAt (fun x : ℝ × ℂ × ℝ => azFactor x.2.1 x.2.2) (1,z,t) := by
    unfold azFactor
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
  have h2 : ContinuousAt (fun x : ℝ × ℂ × ℝ => azFraction x.2.1 x.2.2) (1,z,t) := by
    unfold azFraction
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
  have hw : ContinuousAt (azWave s) ((1:ℝ) * azFraction z t) := by
    apply (azWaveDiff s).continuousOn.continuousAt
    apply Metric.isOpen_ball.mem_nhds
    simpa using azFractionLt hz ht
  have h3 : ContinuousAt (fun x : ℝ × ℂ × ℝ => (x.1:ℂ) * azFraction x.2.1 x.2.2)
      (1,z,t) := ContinuousAt.mul (by fun_prop) h2
  have h4 : ContinuousAt (fun x : ℝ × ℂ × ℝ => ((1:ℝ):ℂ) * azFraction x.2.1 x.2.2)
      (1,z,t) := ContinuousAt.mul continuousAt_const h2
  let q : ℝ × ℂ × ℝ := (1,z,t)
  let a := fun x : ℝ × ℂ × ℝ => (x.1:ℂ) * azFraction x.2.1 x.2.2
  let b := fun x : ℝ × ℂ × ℝ => ((1:ℝ):ℂ) * azFraction x.2.1 x.2.2
  have ha : ContinuousAt a q := h3
  have hb : ContinuousAt b q := h4
  have hw1 : ContinuousAt (azWave s) (a q) := hw
  have hw2 : ContinuousAt (azWave s) (b q) := hw
  have ha' : ContinuousAt (azWave s ∘ a) q := hw1.comp ha
  have hb' : ContinuousAt (azWave s ∘ b) q := hw2.comp hb
  exact (h1.mul ha').sub (h1.mul hb')

theorem azKernelNear (s : ℝ) {R ρ ε : ℝ} (hR : R < 1) (hρ : ρ < 1) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 1, ∀ z : ℂ, ‖z‖ = R → ∀ t : ℝ, |t| ≤ ρ →
      ‖azKernel s r z t - azPhase s t * azWave s z‖ < ε := by
  let K := Metric.sphere (0:ℂ) R ×ˢ Set.Icc (-ρ) ρ
  let V := {x : ℝ × ℂ × ℝ |
    ‖azKernel s x.1 x.2.1 x.2.2 - azKernel s 1 x.2.1 x.2.2‖ < ε}
  have hk : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  have hu : ({1} : Set ℝ) ×ˢ K ⊆ interior V := by
    rintro ⟨r,z,t⟩ ⟨hr,hz,ht⟩
    change r = 1 at hr
    subst r
    have hz' : ‖z‖ < 1 := (show ‖z‖ = R from by simpa using hz).trans_lt hR
    have ht' : |t| < 1 := (abs_le.mpr ht).trans_lt hρ
    rw [mem_interior_iff_mem_nhds]
    exact (azKernelCont s hz' ht').norm.eventually
      (gt_mem_nhds (show ‖azKernel s 1 z t - azKernel s 1 z t‖ < ε by simpa using he))
  obtain ⟨u,v,uo,_,hu',hv',huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hu
  filter_upwards [uo.mem_nhds (hu' (Set.mem_singleton (1:ℝ)))] with r hr
  intro z hz t ht
  have hzt : (z,t) ∈ K := ⟨by simpa using hz,abs_le.mp ht⟩
  have h := interior_subset (huv (show (r,z,t) ∈ u ×ˢ v from ⟨hr,hv' hzt⟩))
  have he' : azKernel s 1 z t = azPhase s t * azWave s z := by
    rw [azKernel,Complex.ofReal_one,one_mul]
    exact azWaveFrac s (ht.trans_lt hρ) (hz.trans_lt hR)
  rw [← he']
  exact h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azPhaseCut (s : ℝ) {ρ : ℝ} (hρ : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) :
    ∃ g : C(AzInterval,ℂ), ∀ t, g t = azPhase s t.val * f t := by
  let g := fun t : AzInterval => azPhase s t.val * f t
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : ρ < |t.val|
    · have h : ContinuousAt (fun t : AzInterval => |t.val|) t := by fun_prop
      apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [h.eventually (lt_mem_nhds ht)] with u hu
      simp [g,hf u hu]
    · have ht' := abs_lt.mp ((le_of_not_gt ht).trans_lt hρ)
      have h1 : 1+t.val ≠ 0 := by linarith
      have h2 : 1-t.val ≠ 0 := by linarith
      unfold g azPhase
      fun_prop (disch := assumption)
  exact ⟨⟨g,hg⟩,fun _ => rfl⟩

theorem azWeightedNear (p : AzPair D F) (c : AzCalculus D F) (s : ℝ)
    {ρ R ε : ℝ} (hρ : ρ < 1) (hR : R < 1) (he : 0 < ε)
    {f : C(AzInterval,ℂ)} (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z : ℂ, ‖z‖ = R →
      ‖azWeightedGen D F s r z * c.ev f - azWave s z • (c.U s * c.ev f)‖ ≤ ε * ‖f‖ := by
  obtain ⟨g,hg⟩ := azPhaseCut s hρ hf
  filter_upwards [(azKernelNear s hR hρ he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with r hr hr' hr₀
  intro z hz
  have hz' := hz.trans_lt hR
  rw [azWeightedEval p c s (le_of_lt hr₀) hr' hz',c.mul_phase s f g hg,← map_mul,
    ← map_smul,← map_sub]
  refine (NonUnitalStarAlgHom.norm_apply_le c.ev _).trans ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro t
  change ‖azSymbol s r hz' t * f t - azWave s z * g t‖ ≤ _
  rw [hg,mul_left_comm (azWave s z),← mul_assoc,← sub_mul,norm_mul]
  by_cases ht : |t.val| ≤ ρ
  · apply mul_le_mul _ (f.norm_coe_le_norm t) (norm_nonneg _) he.le
    rw [azSymbolApply s (le_of_lt hr₀) hr' hz']
    exact (hr z hz t.val ht).le
  · rw [hf t (not_le.mp ht),norm_zero,mul_zero]
    exact mul_nonneg he.le (norm_nonneg _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem azCoefConv {f : ℝ → ℂ → E} {g : ℂ → E}
    (hf : ∀ᶠ r : ℝ in 𝓝[<] 1, DifferentiableOn ℂ (f r) (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z : ℂ, ‖z‖ = 1/2 →
      ‖f r z - g z‖ ≤ ε * L) (k : ℕ) :
    Tendsto (fun r => azCoef (f r) k) (𝓝[<] 1) (𝓝 (azCoef g k)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let A := L * (1/2:ℝ)⁻¹^k
  have ha : 0 ≤ A := by unfold A; positivity
  have he' : 0 < ε/(A+1) := by positivity
  filter_upwards [hf,h _ he'] with r hr hb
  rw [dist_eq_norm,← azCoefSub hr hg]
  refine (azCauchy (hr.sub hg) (R := 1/2) (by norm_num) (by norm_num) hb k).trans_lt ?_
  rw [mul_assoc]
  change ε/(A+1) * A < ε
  exact (mul_lt_mul_of_pos_left (show A < A+1 by linarith) he').trans_eq (div_mul_cancel₀ _ (by positivity))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azEventually : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r ∧ r < 1 := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds
    (zero_lt_one : (0:ℝ)<1))] with r hr h
  exact ⟨le_of_lt h,hr⟩

theorem azRowCut (p : AzPair D F) (c : AzCalculus D F) (s : ℝ)
    {ρ : ℝ} (hρ : ρ < 1)
    {f : C(AzInterval,ℂ)} (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0)
    (k : ℕ) :
    Tendsto (fun r => azWeightedRow D F s r k * c.ev f)
      (𝓝[<] 1) (𝓝 (azCoef (azWave s) k • (c.U s * c.ev f))) := by
  let L := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (c.ev f)
  let T := ContinuousLinearMap.toSpanSingleton ℂ (c.U s * c.ev f)
  let u := fun r => L ∘ azWeightedGen D F s r
  have hu : ∀ᶠ r : ℝ in 𝓝[<] 1, DifferentiableOn ℂ (u r) (Metric.ball 0 1) := by
    filter_upwards [azEventually] with r hr
    exact L.differentiable.comp_differentiableOn
      (azTaylorDiff (azWeightedBound p s hr.1 hr.2))
  have hv := T.differentiable.comp_differentiableOn (azWaveDiff s)
  have hc := azCoefConv hu hv (norm_nonneg f)
    (fun ε he => azWeightedNear p c s hρ (R := 1/2) (by norm_num) he hf) k
  rw [azCoefLin (azWaveDiff s) T k] at hc
  apply hc.congr'
  filter_upwards [azEventually] with r hr
  have hd := azWeightedBound p s hr.1 hr.2
  unfold u azWeightedGen
  rw [azCoefLin (azTaylorDiff hd),azCoefTaylor hd]
  rfl

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azDenseTendsto {u : ℝ → H →L[ℂ] H} {T : H →L[ℂ] H}
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖u r‖ ≤ K)
    {S : Set H} (hd : Dense S)
    (ht : ∀ x ∈ S, Tendsto (fun r => u r x) (𝓝[<] 1) (𝓝 (T x))) (x : H) :
    Tendsto (fun r => u r x) (𝓝[<] 1) (𝓝 (T x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let L := K + ‖T‖ + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (hd x) (ε/2/L) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hL] at hy'
  filter_upwards [hu,Metric.tendsto_nhds.mp (ht y hy) (ε/2) (by positivity)]
    with r hr hr'
  rw [dist_eq_norm] at hr' ⊢
  have h1 : ‖u r - T‖ ≤ L := (norm_sub_le _ _).trans (by unfold L; linarith)
  have h2 : ‖(u r - T) (x-y)‖ < ε/2 :=
    ((u r - T).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_lt
      (by rwa [mul_comm]))
  calc
    _ = ‖(u r - T) (x-y) + (u r y - T y)‖ := by
      rw [map_sub,sub_apply,sub_apply,sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem azRowTendsto (p : AzPair D F) (c : AzCalculus D F) (s : ℝ) (k : ℕ) (x : H) :
    Tendsto (fun r => azWeightedRow D F s r k x)
      (𝓝[<] 1) (𝓝 ((azCoef (azWave s) k • c.U s) x)) := by
  let K := azMajor s (1/2) * (1/2:ℝ)⁻¹^k
  have hK : 0 ≤ K := by unfold K azMajor; positivity
  apply azDenseTendsto (u := fun r => azWeightedRow D F s r k) hK _ c.dense _ x
  · filter_upwards [azEventually] with r hr
    exact azWeightedBoundR p c s hr.1 hr.2 (by norm_num) (by norm_num) k
  · rintro _ ⟨ρ,f,y,_,hρ,hf,rfl⟩
    have he : Continuous (fun a : H →L[ℂ] H => a y) := by fun_prop
    exact (he.tendsto _).comp (azRowCut p c s hρ hf k)

end PureSW
end
