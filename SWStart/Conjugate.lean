import SWStart.Symbol

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azCoeffStar (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (C : H →L[ℂ] H) (n : ℕ) :
    star (azCoeff p C n) = ((-1:ℂ)^n) • azCoeff p (star C) n := by
  induction n with
  | zero =>
    apply azUnique p hi (z := 0) (by simp)
    have h := congrArg star (azCoeffZero p C)
    simp only [star_sub,star_mul,p.dstar,p.fstar,mul_assoc] at h
    simp only [pow_zero,one_smul,zero_smul,add_zero]
    rw [azCoeffZero p (star C)]
    simp only [mul_assoc]
    exact h
  | succ n ih =>
    apply azUnique p hi (z := 0) (by simp)
    have h := congrArg star (azCoeffSucc p C n)
    simp only [star_sub,star_mul,p.dstar,← mul_assoc,ih,mul_smul_comm,smul_mul_assoc,
      ← smul_sub] at h
    simp only [zero_smul,add_zero,mul_smul_comm,smul_mul_assoc,← smul_sub]
    rw [h,azCoeffSucc p (star C) n,pow_succ, mul_smul,neg_one_smul,neg_sub]

theorem azWaveStar (s : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    star (azWave s (-star z)) = azWave s z := by
  obtain ⟨hp,hq⟩ := azPlusMinus hz
  have hp' := Complex.arg_lt_pi_iff.mpr (Or.inl hp.le)
  have hq' := Complex.arg_lt_pi_iff.mpr (Or.inl hq.le)
  have he : 1+ -star z = star (1-z) := by rw [star_sub,star_one,sub_eq_add_neg]
  have he' : 1- -star z = star (1+z) := by rw [star_add,star_one,sub_neg_eq_add]
  rw [azWave,azWaveArg,he,he',Complex.star_def,
    Complex.log_conj _ hq'.ne,Complex.log_conj _ hp'.ne,← Complex.exp_conj]
  simp only [map_div₀,map_sub,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    map_ofNat,starRingEnd_self_apply,azWave,azWaveArg]
  congr 1
  ring

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem azSummableDiff {u : ℕ → ℂ} (h : Summable u) :
    DifferentiableOn ℂ (azTaylor u).sum (Metric.ball 0 1) :=
  azTaylorDiff (M := ∑' n, ‖u n‖) (fun n => h.norm.le_tsum n (fun _ _ => norm_nonneg _))

theorem azSummableCoef {u : ℕ → ℂ} (h : Summable u) (n : ℕ) :
    azCoef (azTaylor u).sum n = u n :=
  azCoefTaylor (M := ∑' n, ‖u n‖) (fun k => h.norm.le_tsum k (fun _ _ => norm_nonneg _)) n

theorem azWeightGen (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (azTaylor (azWeight s r)).sum z = azWave s (r*z) := by
  have h := azWeightSum s hr hr'
  have hs := azTaylorSum (M := ∑' n, ‖azWeight s r n‖)
    (u := azWeight s r) (fun n => h.norm.le_tsum n (fun _ _ => norm_nonneg _)) hz
  apply hs.unique
  convert azWeightValue s hr hr' hz.le using 1
  funext n
  exact mul_comm _ _

theorem azWeightStar (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    star (azWeight s r n) * (-1:ℂ)^n = azWeight s r n := by
  let a := azWeight s r
  let b := fun n : ℕ => star (a n) * (-1:ℂ)^n
  have ha : Summable a := azWeightSum s hr hr'
  have hb : Summable b := by
    apply Summable.of_norm_bounded ha.norm
    intro n
    simp [b,norm_mul,norm_pow]
  have he : (azTaylor b).sum =ᶠ[𝓝 (0:ℂ)] (azTaylor a).sum := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have hz' : ‖(r:ℂ)*z‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr'.le).trans_lt hz
    have ht := (azWeightValue s hr hr' (z := -star z) (by simpa using hz.le)).star
    rw [show (r:ℂ) * -star z = -star ((r:ℂ)*z) by
      rw [star_mul,Complex.star_def,Complex.conj_ofReal,mul_neg,mul_comm],azWaveStar s hz'] at ht
    have hs := azTaylorSum (M := ∑' n, ‖b n‖) (u := b)
      (fun n => hb.norm.le_tsum n (fun _ _ => norm_nonneg _)) hz
    unfold a
    rw [azWeightGen s hr hr' hz]
    apply hs.unique
    convert ht using 1
    funext k
    simp only [b,a,smul_eq_mul,star_mul,star_pow,star_neg,star_star,← neg_one_mul z,mul_pow]
    ring
  have h₁ := ((azTaylor b).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (azTaylorRadius (M := ∑' n, ‖b n‖) (u := b)
      (fun n => hb.norm.le_tsum n (fun _ _ => norm_nonneg _))))).hasFPowerSeriesAt
  have h₂ := ((azTaylor a).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (azTaylorRadius (M := ∑' n, ‖a n‖) (u := a)
      (fun n => ha.norm.le_tsum n (fun _ _ => norm_nonneg _))))).hasFPowerSeriesAt
  have heq := (h₁.congr he).eq_formalMultilinearSeries h₂
  change b n = a n
  rw [← azSummableCoef hb n,← azSummableCoef ha n,heq]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem azDomConv {u : ℝ → ℕ → E} {v : ℕ → E} {V : E} {b : ℕ → ℝ}
    (hb : Summable b) (hv : HasSum v V)
    (h : ∀ k, Tendsto (fun r => u r k) (𝓝[<] 1) (𝓝 (v k)))
    (hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ k, ‖u r k‖ ≤ b k) :
    Tendsto (fun r => ∑' k, u r k) (𝓝[<] 1) (𝓝 V) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hε : 0 < ε/3 := by positivity
  have h1 := Metric.tendsto_nhds.mp hb.hasSum.tendsto_sum_nat _ hε
  have h2 := Metric.tendsto_nhds.mp hv.tendsto_sum_nat _ hε
  obtain ⟨N,hN,hN'⟩ := (h1.and h2).exists
  have hs : Tendsto (fun r => ∑ k ∈ Finset.range N, u r k) (𝓝[<] 1)
      (𝓝 (∑ k ∈ Finset.range N, v k)) :=
    tendsto_finsetSum _ (fun k _ => h k)
  filter_upwards [hu,Metric.tendsto_nhds.mp hs _ hε] with r hr hr'
  have hsm := Summable.of_norm_bounded hb hr
  have ht := (hasSum_nat_add_iff' N).mpr hsm.hasSum
  have htb := (hasSum_nat_add_iff' N).mpr hb.hasSum
  have hsn := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hr (k+N)) htb.summable
  have h3 : dist (∑' k, u r k) (∑ k ∈ Finset.range N, u r k) < ε/3 := by
    rw [dist_eq_norm,← ht.tsum_eq]
    have h4 := (norm_tsum_le_tsum_norm hsn).trans
      (hsn.tsum_le_tsum (fun k => hr (k+N)) htb.summable)
    rw [htb.tsum_eq] at h4
    rw [dist_comm,dist_eq_norm,Real.norm_eq_abs] at hN
    exact h4.trans_lt ((le_abs_self _).trans_lt hN)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h3
    ((dist_triangle _ _ _).trans_lt (add_lt_add hr' hN'))).trans_eq (by ring))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azApprox (p : AzPair D F) (C : H →L[ℂ] H) (s r : ℝ) : H →L[ℂ] H :=
  azBlend (azWeight s r) (azCoeff p C)

theorem azApproxSum (p : AzPair D F) (C : H →L[ℂ] H) (s : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun n => azWeight s r n • azCoeff p C n) (azApprox p C s r) :=
  azBlendSum (azWeightSum s hr hr') (azCoeffBound p C)

theorem azApproxStar (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (C : H →L[ℂ] H) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    star (azApprox p C s r) = azApprox p (star C) s r := by
  apply (azApproxSum p C s hr hr').star.unique
  convert azApproxSum p (star C) s hr hr' using 1
  funext n
  rw [star_smul,azCoeffStar p hi C n,smul_smul,azWeightStar s hr hr' n]

theorem azApproxComm (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    {C : H →L[ℂ] H} {S : Set (H →L[ℂ] H)} (h : AzInput D F C S)
    (b : H →L[ℂ] H) (hb : ∀ X ∈ StarSubalgebra.centralizer ℂ S, b*X = X*b)
    (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    b * azApprox p C s r = azApprox p C s r * b := by
  have hu := azApproxSum p C s hr hr'
  apply (hu.mul_left b).unique
  convert hu.mul_right b using 1
  funext n
  rw [mul_smul_comm,smul_mul_assoc,azCoeffCommutes p hi h b hb n]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azRowPoint (p : AzPair D F) (n k : ℕ) (x : H) : ‖azRow D F n k x‖ ≤ ‖x‖ :=
  ((azRow D F n k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (azRowNorm p n k))

theorem azCoeffVector (p : AzPair D F) (C : H →L[ℂ] H) (n : ℕ) (x : H)
    (hx : Summable (fun k => ‖C (azRow D F 0 k x)‖)) :
    HasSum (fun k => azRow D F n k (C (azRow D F 0 k x))) (azCoeff p C n x) := by
  have hs := Summable.of_norm_bounded hx (fun k => azRowPoint p n k (C (azRow D F 0 k x)))
  have he : ∑' k, azRow D F n k (C (azRow D F 0 k x)) = azCoeff p C n x := by
    apply ext_inner_left ℂ
    intro y
    have h := hs.hasSum.map (innerSL ℂ y) (innerSL ℂ y).continuous
    apply h.unique
    convert azCoeffSum p C n y x using 1
    funext k
    change ⟪y,azRow D F n k (C (azRow D F 0 k x))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left (azRow D F n k),
      ← ContinuousLinearMap.star_eq_adjoint,azRowStar p n k]
  exact he ▸ hs.hasSum

theorem azApproxVector (p : AzPair D F) (C : H →L[ℂ] H) (s : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : H)
    (hx : Summable (fun k => ‖C (azRow D F 0 k x)‖)) :
    azApprox p C s r x =
      ∑' k, azWeightedRow D F s r k (C (azRow D F 0 k x)) := by
  let v := fun n k : ℕ => azWeight s r n • azRow D F n k (C (azRow D F 0 k x))
  have ha := azWeightSum s hr hr'
  have h : Summable (Function.uncurry v) := by
    apply Summable.of_norm_bounded (ha.norm.mul_of_nonneg hx
      (fun n => norm_nonneg _) (fun k => norm_nonneg _))
    rintro ⟨n,k⟩
    change ‖azWeight s r n • azRow D F n k (C (azRow D F 0 k x))‖ ≤
      ‖azWeight s r n‖ * ‖C (azRow D F 0 k x)‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (azRowPoint p n k _) (norm_nonneg _)
  let L := ContinuousLinearMap.apply ℂ H x
  have hh := (azApproxSum p C s hr hr').map L L.continuous
  calc
    _ = ∑' n, ∑' k, v n k := by
      change L (azApprox p C s r) = _
      rw [← hh.tsum_eq]
      apply tsum_congr
      intro n
      exact ((azCoeffVector p C n x hx).const_smul (azWeight s r n)).tsum_eq.symm
    _ = ∑' k, ∑' n, v n k := h.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro k
      let T := ContinuousLinearMap.apply ℂ H (C (azRow D F 0 k x))
      exact ((azBlendSum ha (fun n => azRowNorm p n k)).map T T.continuous).tsum_eq

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

def azLocalized (f : C(AzInterval,ℂ)) (k : ℕ) := azRoot * azCoord^k * f

theorem azLocalNorm {ρ : ℝ} (hρ : 0 < ρ) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) (k : ℕ) :
    ‖azLocalized f k‖ ≤ ρ^k * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ρ^k*‖f‖)).mpr
  intro t
  change ‖(Real.sqrt (1-t.val^2):ℂ) * (t.val:ℂ)^k * f t‖ ≤ _
  by_cases h : |t.val| ≤ ρ
  · rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
    have he : Real.sqrt (1-t.val^2) ≤ 1 := by
      exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) he).trans
      (pow_le_pow_left₀ (abs_nonneg _) h k)) (f.norm_coe_le_norm t)
      (norm_nonneg _) (by positivity)
  · rw [hf t (not_le.mp h),mul_zero,norm_zero]
    positivity

theorem azLocalEval (c : AzCalculus D F) (f : C(AzInterval,ℂ)) (k : ℕ) :
    c.ev (azLocalized f k) = azRow D F 0 k * c.ev f := by
  simp only [azLocalized,map_mul,map_pow,c.coord,c.root,azRow]

theorem azLocalVector (c : AzCalculus D F) (C : H →L[ℂ] H)
    {ρ : ℝ} (hρ : 0 < ρ) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) (x : H) (k : ℕ) :
    ‖C (azRow D F 0 k (c.ev f x))‖ ≤ ‖C‖ * (ρ^k * ‖f‖ * ‖x‖) := by
  rw [← mul_apply_eq_comp (azRow D F 0 k),← azLocalEval c f k]
  apply (C.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((c.ev (azLocalized f k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((NonUnitalStarAlgHom.norm_apply_le c.ev _).trans (azLocalNorm hρ hf k)) (norm_nonneg _))

theorem azLocalSummable (c : AzCalculus D F) (C : H →L[ℂ] H)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) (x : H) :
    Summable (fun k => ‖C (azRow D F 0 k (c.ev f x))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (azLocalVector c C hρ hf x)
    ((((summable_geometric_of_lt_one hρ.le hρ').mul_right ‖f‖).mul_right ‖x‖).mul_left ‖C‖)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azLocalWave (s : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) :
    Summable (fun k => azCoef (azWave s) k • azLocalized f k) := by
  have h : ‖(ρ:ℂ)‖ < 1 := by simpa [abs_of_pos hρ] using hρ'
  have hs := (azCoefSum (azWaveDiff s) h).summable.norm
  apply Summable.of_norm_bounded (hs.mul_right ‖f‖)
  intro k
  rw [norm_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hρ.le,
    mul_comm (ρ^k),mul_assoc]
  exact mul_le_mul_of_nonneg_left (azLocalNorm hρ hf k) (norm_nonneg _)

theorem azLocalPhase (c : AzCalculus D F) (s : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) :
    c.U (-s) * c.ev f = c.ev (∑' k, azCoef (azWave s) k • azLocalized f k) := by
  apply c.mul_phase
  intro t
  rw [← ContinuousMap.tsum_apply (azLocalWave s hρ hρ' hf) t]
  by_cases h : |t.val| ≤ ρ
  · have ht : |t.val| < 1 := h.trans_lt hρ'
    have hs := azCoefSum (azWaveDiff s) (z := (t.val:ℂ)) (by simpa using ht)
    rw [← azWaveReal s ht,← ((hs.mul_left (Real.sqrt (1-t.val^2):ℂ)).mul_right (f t)).tsum_eq]
    apply tsum_congr
    intro k
    change azCoef (azWave s) k * ((Real.sqrt (1-t.val^2):ℂ) * (t.val:ℂ)^k * f t) =
      (Real.sqrt (1-t.val^2):ℂ) * ((t.val:ℂ)^k • azCoef (azWave s) k) * f t
    rw [smul_eq_mul]
    ring
  · simp [azLocalized,hf t (not_le.mp h)]

theorem azLocalLimit (c : AzCalculus D F) (C : H →L[ℂ] H) (s : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) (x : H) :
    HasSum (fun k => (azCoef (azWave s) k • c.U s) (C (azRow D F 0 k (c.ev f x))))
      ((c.U s * C * star (c.U s)) (c.ev f x)) := by
  have hh : Continuous c.ev := by
    have h : Continuous c.ev.toAlgHom.toLinearMap :=
      (c.ev.toAlgHom.toLinearMap.mkContinuous 1 (by
        intro y
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le c.ev y)).continuous
    exact h
  let L := ContinuousLinearMap.apply ℂ H x
  have he := ((azLocalWave s hρ hρ' hf).hasSum.map c.ev hh).map L L.continuous
  have ht := (he.map C C.continuous).map (c.U s) (c.U s).continuous
  rw [c.star_U,← mul_apply_eq_comp,mul_assoc (c.U s * C),azLocalPhase c s hρ hρ' hf]
  convert ht using 1
  funext k
  simp only [Function.comp_apply,map_smul,azLocalEval c f k,L,ContinuousLinearMap.apply_apply,
    mul_apply_eq_comp]
  rfl

  rfl

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azApproxTendsto (p : AzPair D F) (c : AzCalculus D F)
    (C : H →L[ℂ] H) (s : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {f : C(AzInterval,ℂ)}
    (hf : ∀ t : AzInterval, ρ < |t.val| → f t = 0) (x : H) :
    Tendsto (fun r => azApprox p C s r (c.ev f x)) (𝓝[<] 1)
      (𝓝 ((c.U s * C * star (c.U s)) (c.ev f x))) := by
  obtain ⟨R,hR,hR'⟩ := exists_between hρ'
  have hR₀ := hρ.trans hR
  let y := fun k : ℕ => C (azRow D F 0 k (c.ev f x))
  let u := fun r k => azWeightedRow D F s r k (y k)
  let b := fun k : ℕ => (azMajor s R * (‖C‖ * (‖f‖ * ‖x‖))) * (ρ/R)^k
  have hb : Summable b := (summable_geometric_of_lt_one
    (div_nonneg hρ.le hR₀.le) ((div_lt_one hR₀).mpr hR)).mul_left _
  have hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ k, ‖u r k‖ ≤ b k := by
    filter_upwards [azEventually] with r hr
    intro k
    refine ((azWeightedRow D F s r k).le_opNorm (y k)).trans ?_
    have hv := azWeightedBoundR p c s hr.1 hr.2 hR₀ hR' k
    refine (mul_le_mul hv (azLocalVector c C hρ hf x k)
      (norm_nonneg _) ((norm_nonneg _).trans hv)).trans ?_
    unfold b
    rw [div_eq_mul_inv,mul_pow]
    exact le_of_eq (by ring)
  have ht := azDomConv hb (azLocalLimit c C s hρ hρ' hf x)
    (fun k => azRowTendsto p c s k (y k)) hu
  apply ht.congr'
  filter_upwards [azEventually] with r hr
  exact (azApproxVector p C s hr.1 hr.2 (c.ev f x) (azLocalSummable c C hρ hρ' hf x)).symm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azDenseTest {S : Set H} (hS : Dense S) {u v : H →L[ℂ] H}
    (h : ∀ x ∈ S, ∀ y ∈ S, ⟪y,u x⟫_ℂ = ⟪y,v x⟫_ℂ) : u = v := by
  have he : S ⊆ {x | u x = v x} := by
    intro x hx
    apply ext_inner_left ℂ
    intro y
    have hs : IsClosed {w : H | ⟪w,u x⟫_ℂ = ⟪w,v x⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun t ht => h x hx t ht) hs (hS y)
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal he (isClosed_eq u.continuous v.continuous) (hS x)

theorem azCommLimit {A B : ℝ → H →L[ℂ] H} {T b : H →L[ℂ] H} {x y : H}
    (ha : Tendsto (fun r => A r x) (𝓝[<] 1) (𝓝 (T x)))
    (hb : Tendsto (fun r => B r y) (𝓝[<] 1) (𝓝 (star T y)))
    (hc : ∀ᶠ r : ℝ in 𝓝[<] 1, b*A r = A r*b ∧ star (A r) = B r) :
    ⟪y,(b*T) x⟫_ℂ = ⟪y,(T*b) x⟫_ℂ := by
  have he : Continuous (fun w : H => ⟪y,b w⟫_ℂ) := by fun_prop
  have hf : Continuous (fun w : H => ⟪w,b x⟫_ℂ) := by fun_prop
  have ht := (he.tendsto (T x)).comp ha
  have hu := (hf.tendsto (star T y)).comp hb
  have hh : ⟪y,b (T x)⟫_ℂ = ⟪star T y,b x⟫_ℂ := by
    apply tendsto_nhds_unique (ht.congr' _) hu
    filter_upwards [hc] with r hr
    change ⟪y,b (A r x)⟫_ℂ = ⟪B r y,b x⟫_ℂ
    rw [← hr.2,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ← mul_apply_eq_comp,hr.1,mul_apply_eq_comp]
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at hh
  exact hh

theorem azConjugateComm (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    {C : H →L[ℂ] H} {S : Set (H →L[ℂ] H)} (h : AzInput D F C S)
    (c : AzCalculus D F) (s : ℝ) (b : H →L[ℂ] H)
    (hb : ∀ X ∈ StarSubalgebra.centralizer ℂ S, b*X = X*b) :
    b*(c.U s * C * star (c.U s)) = (c.U s * C * star (c.U s))*b := by
  apply azDenseTest c.dense
  rintro _ ⟨ρ,f,x,hρ,hρ',hf,rfl⟩ _ ⟨η,g,y,hη,hη',hg,rfl⟩
  apply azCommLimit (A := azApprox p C s) (B := azApprox p (star C) s)
  · exact azApproxTendsto p c C s hρ hρ' hf x
  · rw [star_mul,star_star,star_mul,← mul_assoc]
    exact azApproxTendsto p c (star C) s hη hη' hg y
  · filter_upwards [azEventually] with r hr
    exact ⟨azApproxComm p hi h b hb s hr.1 hr.2,azApproxStar p hi C s hr.1 hr.2⟩

/-- The imaginary-line pencil implies invariance under the full modular unitary group. -/
theorem azConjugate (D F C : H →L[ℂ] H) (S : Set (H →L[ℂ] H))
    (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) (c : AzCalculus D F) (s : ℝ) :
    c.U s * C * star (c.U s) ∈ StarSubalgebra.centralizer ℂ S := by
  rw [StarSubalgebra.mem_centralizer_iff]
  intro b hb
  exact ⟨azConjugateComm p hi h c s b (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).1),
    azConjugateComm p hi h c s (star b) (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).2)⟩

end PureSW
end
