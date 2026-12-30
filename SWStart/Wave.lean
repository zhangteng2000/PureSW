import SWStart.ModInterval

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A power series in one complex variable with Banach-space coefficients. -/
def azTaylor (u : ℕ → E) : FormalMultilinearSeries ℂ ℂ E :=
  fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (u k)

theorem azTaylorRadius {u : ℕ → E} {M : ℝ} (hu : ∀ k, ‖u k‖ ≤ M) :
    1 ≤ (azTaylor u).radius := by
  have h := (azTaylor u).le_radius_of_bound M (r := 1) (by
    intro k
    simpa only [azTaylor,ContinuousMultilinearMap.norm_mkPiRing,NNReal.coe_one,one_pow,
      mul_one] using hu k)
  simpa using h

theorem azTaylorSum {u : ℕ → E} {M : ℝ} (hu : ∀ k, ‖u k‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z^k • u k) ((azTaylor u).sum z) := by
  have he : z ∈ Metric.eball 0 (azTaylor u).radius := by
    rw [Metric.mem_eball]
    apply lt_of_lt_of_le _ (azTaylorRadius hu)
    rw [edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]
    exact hz
  simpa only [azTaylor,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using! (azTaylor u).hasSum he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azRowNorm (p : AzPair D F) (n k : ℕ) : ‖azRow D F n k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hb := azRowBound p.dstar p.fstar p.defect p.comm n x (k+1)
  rw [Finset.sum_range_succ] at hb
  exact le_of_sq_le_sq (le_of_add_le_of_nonneg_right hb
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (norm_nonneg _)

theorem azRowStar (p : AzPair D F) (n k : ℕ) :
    star (azRow D F n k) = azRow D F n k := by
  induction n generalizing k with
  | zero =>
    simp only [azRow,star_mul,star_pow,p.dstar,p.fstar,(p.comm.pow_right k).eq]
  | succ n ih =>
    induction k with
    | zero =>
      rw [eq_neg_of_add_eq_zero_left (azRowHead p n),star_neg,star_mul,
        p.dstar,ih,← (azRowComm p n 0).eq]
    | succ k hk =>
      rw [eq_sub_of_add_eq (azRowSucc p n k),star_sub,star_add,star_mul,star_mul,
        hk,p.dstar,ih,ih,← (azRowComm p (n+1) k).eq,← (azRowComm p n (k+1)).eq]

def azRowGen (D F : H →L[ℂ] H) (n : ℕ) : ℂ → H →L[ℂ] H :=
  (azTaylor (azRow D F n)).sum

theorem azRowGenSum (p : AzPair D F) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z^k • azRow D F n k) (azRowGen D F n z) :=
  azTaylorSum (azRowNorm p n) hz

theorem azRowGenZero (p : AzPair D F) {z : ℂ} (hz : ‖z‖ < 1) :
    azRowGen D F 0 z * (1 - z • D) = F := by
  have h := azRowGenSum p 0 hz
  have l := (hasSum_nat_add_iff' 1).mpr h
  have r := (h.mul_right D).const_smul z
  simp only [Finset.sum_range_one,pow_zero,one_smul,azRow,mul_one] at l
  have he : azRowGen D F 0 z - F = z • (azRowGen D F 0 z * D) := by
    apply l.unique
    convert r using 1
    funext k
    simp only [azRow,pow_succ D,pow_succ' z,smul_mul_assoc,smul_smul,mul_assoc]
  rw [mul_sub,mul_one,mul_smul_comm,← he,sub_sub_cancel]

theorem azRowGenSucc (p : AzPair D F) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    azRowGen D F (n+1) z * (1 - z • D) = azRowGen D F n z * (z • 1 - D) := by
  have h := azRowGenSum p (n+1) hz
  have t := azRowGenSum p n hz
  have l := (hasSum_nat_add_iff' 1).mpr (h.add (t.mul_right D))
  have r := ((h.mul_right D).add t).const_smul z
  simp only [Finset.sum_range_one,pow_zero,one_smul,azRowHead p n,sub_zero] at l
  have he : azRowGen D F (n+1) z + azRowGen D F n z * D =
      z • (azRowGen D F (n+1) z * D + azRowGen D F n z) := by
    apply l.unique
    convert r using 1
    funext k
    rw [smul_mul_assoc,← smul_add,azRowSucc p n,
      smul_mul_assoc,← smul_add,smul_smul,pow_succ' z]
  rw [smul_add] at he
  rw [mul_sub,mul_one,mul_smul_comm,mul_sub,mul_smul_comm,mul_one]
  rw [← sub_eq_zero] at he ⊢
  rw [← he]
  abel

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Fixed-center Taylor coefficients on the open unit disk. -/
def azCoef (f : ℂ → E) (n : ℕ) : E :=
  cauchyPowerSeries f 0 (1/2) n (fun _ => 1)

theorem azAnalyticAt {f : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    HasFPowerSeriesAt f (cauchyPowerSeries f 0 R) 0 := by
  have hd := h.mono (Metric.closedBall_subset_ball hR')
  exact (DifferentiableOn.hasFPowerSeriesOnBall (R := ⟨R,hR.le⟩) hd hR).hasFPowerSeriesAt

theorem azCoefEq {f : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    {R : ℝ} (hR : 0 < R) (hR' : R < 1) (n : ℕ) :
    azCoef f n = cauchyPowerSeries f 0 R n (fun _ => 1) := by
  unfold azCoef
  rw [(azAnalyticAt h (R := 1/2) (by norm_num) (by norm_num)).eq_formalMultilinearSeries
    (azAnalyticAt h hR hR')]

theorem azCoefSum {f : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => z^n • azCoef f n) (f z) := by
  obtain ⟨R,hzR,hR'⟩ := exists_between hz
  have hR := lt_of_le_of_lt (norm_nonneg z) hzR
  have hd := h.mono (Metric.closedBall_subset_ball hR')
  have ha := DifferentiableOn.hasFPowerSeriesOnBall (R := ⟨R,hR.le⟩) hd hR
  let r : NNReal := ⟨R,hR.le⟩
  have hm : z ∈ Metric.eball 0 (r : ENNReal) := by
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
    exact hzR
  have hs := ha.hasSum hm
  rw [zero_add] at hs
  convert hs using 1
  funext n
  rw [azCoefEq h hR hR' n]
  exact FormalMultilinearSeries.apply_eq_pow_smul_coeff.symm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def azFraction (z : ℂ) (t : ℝ) : ℂ := (z-t)/(1-z*t)
def azFactor (z : ℂ) (t : ℝ) : ℂ := (Real.sqrt (1-t^2) : ℂ)/(1-z*t)

theorem azNonzero {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    1-z*t ≠ 0 := by
  have h : ‖z*(t:ℂ)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht) hz
  exact sub_ne_zero.mpr (fun he => by rw [← he,norm_one] at h; exact lt_irrefl _ h)

theorem azNormSq (z : ℂ) (t : ℝ) :
    ‖1-z*t‖^2 - ‖z-t‖^2 = (1-t^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im]
  ring

theorem azFractionEnergy {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    1 - ‖azFraction z t‖^2 = (1-‖z‖^2) * ‖azFactor z t‖^2 := by
  have ht' : 0 ≤ 1-t^2 := by nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have h := norm_ne_zero_iff.mpr (azNonzero hz ht)
  rw [azFraction,azFactor,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),div_pow,div_pow,Real.sq_sqrt ht']
  field_simp
  linarith only [azNormSq z t]

theorem azFractionBound {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    ‖azFraction z t‖ ≤ 1 := by
  have hz' : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have h := mul_nonneg hz' (sq_nonneg ‖azFactor z t‖)
  rw [← azFractionEnergy hz ht] at h
  nlinarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem azCauchy {f : ℂ → E} (h : DifferentiableOn ℂ f (Metric.ball 0 1))
    {R C : ℝ} (hR : 0 < R) (hR' : R < 1)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ C) (k : ℕ) :
    ‖azCoef f k‖ ≤ C * R⁻¹ ^ k := by
  rw [azCoefEq h hR hR' k]
  have h₁ := (cauchyPowerSeries f 0 R k).le_opNorm (fun _ => 1)
  simp only [norm_one,Finset.prod_const_one,mul_one] at h₁
  refine h₁.trans ((norm_cauchyPowerSeries_le _ _ _ _).trans ?_)
  rw [abs_of_pos hR]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hb' : ‖∫ θ in (0:ℝ)..2*Real.pi, ‖f (circleMap 0 R θ)‖‖ ≤ C * |2*Real.pi-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [norm_norm]
    exact hb _ (by simpa only [Metric.mem_sphere,dist_zero_right] using
      circleMap_mem_sphere (0 : ℂ) hR.le θ)
  rw [sub_zero,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hb'
  exact (inv_mul_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr (by
    rw [mul_comm (2 * Real.pi) C]
    exact (le_abs_self _).trans hb')

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem azLogDiff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.log z := by
  have hn : z ≠ 0 := fun h => by rw [h,Complex.zero_re] at hz; exact lt_irrefl _ hz
  have harg := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  have hlog : ContinuousAt Complex.log z := by
    have hr : ContinuousAt (fun x : ℂ => Real.log ‖x‖) z :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).comp continuous_norm.continuousAt
    have he : Complex.log = fun x => (Real.log ‖x‖ : ℂ) + (x.arg : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.log_re,Complex.log_im]
    rw [he]
    exact (Complex.continuous_ofReal.continuousAt.comp hr).add
      ((Complex.continuous_ofReal.continuousAt.comp harg).mul continuousAt_const)
  apply (HasDerivAt.of_local_left_inverse hlog (Complex.hasDerivAt_exp _) (Complex.exp_ne_zero _) ?_).differentiableAt
  filter_upwards [isOpen_ne.mem_nhds hn] with y hy
  exact Complex.exp_log hy

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def azWaveArg (s : ℝ) (z : ℂ) : ℂ :=
  ((s:ℂ)*Complex.I*(Complex.log (1-z) - Complex.log (1+z))
    - (Complex.log (1-z) + Complex.log (1+z))) / 2

def azWave (s : ℝ) (z : ℂ) : ℂ := Complex.exp (azWaveArg s z)

theorem azPlusMinus {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (1-z).re ∧ 0 < (1+z).re := by
  have he := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)
  rw [Complex.sub_re,Complex.add_re,Complex.one_re]
  constructor <;> linarith

theorem azWaveDiff (s : ℝ) : DifferentiableOn ℂ (azWave s) (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  obtain ⟨hl,hr⟩ := azPlusMinus hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1-w)) z :=
    (azLogDiff hl).comp z (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1+w)) z :=
    (azLogDiff hr).comp z (by fun_prop)
  have hc : DifferentiableAt ℂ (fun _ : ℂ => (s:ℂ) * Complex.I) z := by fun_prop
  have h : DifferentiableAt ℂ (azWaveArg s) z :=
    ((hc.mul (h1.sub h2)).sub (h1.add h2)).div_const 2
  exact ((Complex.differentiable_exp (𝕜 := ℂ) _).comp z h).differentiableWithinAt

theorem azWaveBound (s : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖^2) * ‖azWave s z‖^2 ≤ Real.exp (|s| * (2*Real.pi)) := by
  obtain ⟨hl,hr⟩ := azPlusMinus hz
  have hl' : 0 < ‖1-z‖ := by
    exact norm_pos_iff.mpr fun h => by rw [h,Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hr' : 0 < ‖1+z‖ := by
    exact norm_pos_iff.mpr fun h => by rw [h,Complex.zero_re] at hr; exact lt_irrefl _ hr
  have le : 1-‖z‖^2 ≤ ‖1-z‖*‖1+z‖ := by
    rw [← norm_mul,show (1-z)*(1+z) = 1-z^2 by ring,← norm_pow]
    simpa only [norm_one] using norm_sub_norm_le (1:ℂ) (z^2)
  refine (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans ?_
  rw [azWave,Complex.norm_exp,← Real.exp_log hl',← Real.exp_log hr',
    ← Real.exp_add,sq (Real.exp _),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he : (azWaveArg s z).re + (azWaveArg s z).re =
      s * ((1+z).arg - (1-z).arg) - (Real.log ‖1-z‖ + Real.log ‖1+z‖) := by
    simp only [azWaveArg,Complex.div_ofNat_re,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.log_re,Complex.log_im]
    ring
  rw [he]
  have hb : |(1+z).arg-(1-z).arg| ≤ 2*Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [Complex.arg_le_pi (1+z),Complex.arg_le_pi (1-z),
      Complex.neg_pi_lt_arg (1+z),Complex.neg_pi_lt_arg (1-z)]
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
  rw [← abs_mul] at hh
  linarith [(le_abs_self _).trans hh]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem azFractionLt {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : |t| < 1) :
    ‖azFraction z t‖ < 1 := by
  have hz' : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have ht' : 0 < 1-t^2 := by nlinarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hf : azFactor z t ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht').ne') (azNonzero hz ht.le)
  have h := mul_pos hz' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))
  rw [← azFractionEnergy hz ht.le] at h
  nlinarith

theorem azPhaseDiff (s : ℝ) {t d : ℝ} (ht : |t| < 1) (hd : |d| < 1) :
    azPhase (-s) ((d-t)/(1-d*t)) = azPhase s t * azPhase (-s) d := by
  have hx : 0 < 1-d*t := sub_pos.mpr ((le_abs_self _).trans_lt (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg d) ht.le).trans_lt hd))
  have hp : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  have hq : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
  have hu : 0 < 1-d := by linarith [(abs_lt.mp hd).2]
  have hv : 0 < 1+d := by linarith [(abs_lt.mp hd).1]
  have he : 1+(d-t)/(1-d*t) = ((1+d)*(1-t))/(1-d*t) := by field_simp; ring
  have he' : 1-(d-t)/(1-d*t) = ((1-d)*(1+t))/(1-d*t) := by field_simp; ring
  simp only [azPhase,← Complex.exp_add,he,he',
    Real.log_div (mul_pos hv hp).ne' hx.ne',Real.log_div (mul_pos hu hq).ne' hx.ne',
    Real.log_mul hv.ne' hp.ne',Real.log_mul hu.ne' hq.ne',Complex.ofReal_neg,
    Complex.ofReal_sub,Complex.ofReal_add]
  congr 1
  ring

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem azRootExp {t : ℝ} (ht : |t| < 1) :
    (Real.sqrt (1-t^2) : ℂ) =
      Complex.exp (((Real.log (1-t) + Real.log (1+t) : ℝ) : ℂ) / 2) := by
  have hp : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  have hq : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
  have he : 1-t^2 = (1-t)*(1+t) := by ring
  rw [← Real.log_mul hp.ne' hq.ne',← he]
  have hr : Real.sqrt (1-t^2) = Real.exp (Real.log (1-t^2) / 2) := by
    have hk : 0 < 1-t^2 := by rw [he]; positivity
    have hsq : Real.exp (Real.log (1-t^2) / 2)^2 = 1-t^2 := by
      rw [sq,← Real.exp_add,add_halves,Real.exp_log hk]
    exact (Real.sqrt_eq_iff_mul_self_eq hk.le (Real.exp_pos _).le).mpr
      (by simpa only [pow_two] using hsq.symm)
  rw [hr,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat]

theorem azWaveReal (s : ℝ) {t : ℝ} (ht : |t| < 1) :
    (Real.sqrt (1-t^2) : ℂ) * azWave s t = azPhase (-s) t := by
  have hp : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  have hq : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
  rw [azRootExp ht,azWave,azWaveArg,azPhase,← Complex.exp_add,
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_log hp.le,Complex.ofReal_log hq.le,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
  congr 1
  ring

theorem azWaveFracReal (s : ℝ) {t d : ℝ} (ht : |t| < 1) (hd : |d| < 1) :
    azFactor d t * azWave s (azFraction d t) = azPhase s t * azWave s d := by
  let w := (d-t)/(1-d*t)
  have hd' : ‖(d:ℂ)‖ < 1 := by simpa using hd
  have hwc : azFraction d t = (w:ℂ) := by
    simp only [azFraction,w,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  have hw := azFractionLt hd' ht
  rw [hwc,Complex.norm_real,Real.norm_eq_abs] at hw
  have hx : 0 < 1-d*t := sub_pos.mpr ((le_abs_self _).trans_lt (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg d) ht.le).trans_lt hd))
  have hd₀ : 0 < 1-d^2 := by nlinarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2]
  have ht₀ : 0 < 1-t^2 := by nlinarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hroot : Real.sqrt (1-d^2) * (Real.sqrt (1-t^2)/(1-d*t)) = Real.sqrt (1-w^2) := by
    have hh : 1-w^2 = (1-d^2)*((1-t^2)/(1-d*t)^2) := by
      unfold w
      field_simp
      ring
    rw [hh,Real.sqrt_mul hd₀.le,Real.sqrt_div ht₀.le,Real.sqrt_sq hx.le]
  have hroot' : (Real.sqrt (1-d^2) : ℂ) * azFactor d t = (Real.sqrt (1-w^2) : ℂ) := by
    rw [← hroot,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_one]
    rfl
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd₀).ne')
  rw [hwc,← mul_assoc,hroot',azWaveReal s hw,
    mul_left_comm (Real.sqrt (1-d^2) : ℂ),azWaveReal s hd]
  exact azPhaseDiff s ht hd

theorem azRealFrequent :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, ∃ d : ℝ, |d| < 1 ∧ z = d := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      exact Complex.ofReal_ne_zero.mpr ht
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
  exact ⟨t, by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht, rfl⟩

theorem azWaveFrac (s : ℝ) {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    azFactor z t * azWave s (azFraction z t) = azPhase s t * azWave s z := by
  let B := Metric.ball (0 : ℂ) 1
  have h1 : DifferentiableOn ℂ (fun z : ℂ => azFraction z t) B := by
    unfold azFraction
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact azNonzero (by simpa [B] using hz) ht.le
  have h2 : DifferentiableOn ℂ (fun z : ℂ => azFactor z t) B := by
    unfold azFactor
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact azNonzero (by simpa [B] using hz) ht.le
  have h3 : MapsTo (fun z => azFraction z t) B B :=
    fun z hz => by simpa [B] using azFractionLt (z := z) (by simpa [B] using hz) ht
  have hw := ((azWaveDiff s).comp h1 h3).analyticOnNhd Metric.isOpen_ball
  have hp : AnalyticOnNhd ℂ (fun _ => azPhase s t) B := analyticOnNhd_const
  apply ((h2.analyticOnNhd Metric.isOpen_ball).mul hw).eqOn_of_preconnected_of_frequently_eq
    (hp.mul ((azWaveDiff s).analyticOnNhd Metric.isOpen_ball))
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self zero_lt_one) _
    (show z ∈ B by simpa [B] using hz)
  apply azRealFrequent.mono
  rintro _ ⟨d,hd,rfl⟩
  exact azWaveFracReal s ht hd

end PureSW
end
