import SWStart.NormalDiagonal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two-channel recursion for a self-adjoint contraction and its defect. -/
def azAux (D F : (H →L[ℂ] H)) (u : ℕ → (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H)
  | 0 => 0
  | n+1 => D * azAux D F u n + F * u n

def azNext (D F : (H →L[ℂ] H)) (u : ℕ → (H →L[ℂ] H)) (k : ℕ) : (H →L[ℂ] H) :=
  F * azAux D F u k - D * u k

def azRow (D F : (H →L[ℂ] H)) : ℕ → ℕ → (H →L[ℂ] H)
  | 0 => fun k => F * D ^ k
  | n+1 => azNext D F (azRow D F n)

variable {D F : (H →L[ℂ] H)}

theorem azEnergy (hD : star D = D) (hF : star F = F)
    (he : F*F = 1-D*D) (x : H) :
    ‖D x‖^2 + ‖F x‖^2 = ‖x‖^2 := by
  have h (T : (H →L[ℂ] H)) (ht : star T = T) :
      ⟪x,(T*T) x⟫_ℂ = (‖T x‖ : ℂ)^2 := by
    rw [mul_apply_eq_comp, ← ht, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ht, inner_self_eq_norm_sq_to_K]
    rfl
  have hx := h F hF
  rw [he,sub_apply,one_apply_eq_self,inner_sub_right,h D hD,
    inner_self_eq_norm_sq_to_K] at hx
  change (‖x‖ : ℂ)^2 - (‖D x‖ : ℂ)^2 = (‖F x‖ : ℂ)^2 at hx
  have hh : (‖D x‖ : ℂ)^2 + (‖F x‖ : ℂ)^2 = (‖x‖ : ℂ)^2 := by
    rw [← hx]
    ring
  exact_mod_cast hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

theorem azPairEnergy (hD : star D = D) (hF : star F = F) (he : F*F = 1-D*D)
    (hc : Commute F D) (x y : H) :
    ‖D x + F y‖^2 + ‖F x - D y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have hi : ⟪D x, F y⟫_ℂ = ⟪F x, D y⟫_ℂ := by
    have ad : D.adjoint = D := hD
    have af : F.adjoint = F := hF
    rw [← ContinuousLinearMap.adjoint_inner_right D,ad,← mul_apply_eq_comp,← hc.eq,
      mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_right F,af]
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),hi]
  linarith only [azEnergy hD hF he x,azEnergy hD hF he y]

theorem azRowBound (hD : star D = D) (hF : star F = F) (he : F*F = 1-D*D)
    (hc : Commute F D) (n : ℕ) (x : H) (m : ℕ) :
    ∑ k ∈ Finset.range m, ‖azRow D F n k x‖^2 ≤ ‖x‖^2 := by
  induction n generalizing m with
  | zero =>
    suffices h : (∑ k ∈ Finset.range m, ‖azRow D F 0 k x‖^2) + ‖(D^m) x‖^2 = ‖x‖^2 by
      exact le_of_add_le_of_nonneg_left h.le (sq_nonneg _)
    induction m with
    | zero => simp [one_apply_eq_self]
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ' D,mul_apply_eq_comp,azRow,mul_apply_eq_comp]
      rw [azRow] at ih
      linarith only [ih,azEnergy hD hF he ((D^m) x)]
  | succ n ih =>
    let u := azRow D F n
    suffices h : (∑ k ∈ Finset.range m, ‖azNext D F u k x‖^2) + ‖azAux D F u m x‖^2 =
        ∑ k ∈ Finset.range m, ‖u k x‖^2 by
      rw [azRow]
      exact (le_of_add_le_of_nonneg_left h.le (sq_nonneg _)).trans (ih m)
    induction m with
    | zero => simp [azAux]
    | succ m hm =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,azAux,azNext,add_apply,
        sub_apply]
      simp only [mul_apply_eq_comp]
      linarith only [hm,azPairEnergy hD hF he hc (azAux D F u m x) (u m x)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

structure AzPair (D F : H →L[ℂ] H) : Prop where
  dstar : star D = D
  fstar : star F = F
  defect : F*F = 1-D*D
  comm : Commute F D

variable (p : AzPair D F)

theorem azSummable (p : AzPair D F) (n : ℕ) (x : H) :
    Summable (fun k => ‖azRow D F n k x‖^2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (azRowBound p.dstar p.fstar p.defect p.comm n x)

def azColVec (p : AzPair D F) (n : ℕ) (x : H) : Copies H :=
  ⟨fun k => azRow D F n k x, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using azSummable p n x⟩

theorem azColVecBound (p : AzPair D F) (n : ℕ) (x : H) :
    ‖azColVec p n x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le (by simp) (norm_nonneg _)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact le_of_tendsto_of_tendsto' (azSummable p n x).hasSum.tendsto_sum_nat
    tendsto_const_nhds (azRowBound p.dstar p.fstar p.defect p.comm n x)

def azCol (p : AzPair D F) (n : ℕ) : H →L[ℂ] Copies H :=
  LinearMap.mkContinuous
    ({ toFun := azColVec p n
       map_add' := fun x y => lp.ext (funext fun k => map_add (azRow D F n k) x y)
       map_smul' := fun c x => lp.ext (funext fun k => map_smul (azRow D F n k) c x) } :
      H →ₗ[ℂ] Copies H) 1 (by
        intro x
        rw [one_mul]
        exact azColVecBound p n x)

theorem azColNorm (p : AzPair D F) (n : ℕ) : ‖azCol p n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]
    exact azColVecBound p n x)

theorem azColApply (n : ℕ) (x : H) (k : ℕ) : azCol p n x k = azRow D F n k x := rfl


theorem azRowComm (p : AzPair D F) (n k : ℕ) : Commute (azRow D F n k) D := by
  induction n generalizing k with
  | zero =>
    rw [azRow]
    exact p.comm.mul_left ((Commute.refl D).pow_left k)
  | succ n ih =>
    have ht : Commute (azAux D F (azRow D F n) k) D := by
      induction k with
      | zero => rw [azAux]; exact Commute.zero_left _
      | succ k hk =>
        rw [azAux]
        exact ((Commute.refl D).mul_left hk).add_left (p.comm.mul_left (ih k))
    rw [azRow,azNext]
    exact (p.comm.mul_left ht).sub_left ((Commute.refl D).mul_left (ih k))

theorem azRowSucc (p : AzPair D F) (n k : ℕ) :
    azRow D F (n+1) (k+1) + azRow D F n (k+1)*D =
      azRow D F (n+1) k*D + azRow D F n k := by
  rw [(azRowComm p n (k+1)).eq,(azRowComm p (n+1) k).eq,azRow,azNext,azNext,azAux,
    mul_add,← mul_assoc F D,← mul_assoc F F,p.comm.eq,p.defect]
  noncomm_ring

theorem azRowHead (p : AzPair D F) (n : ℕ) :
    azRow D F (n+1) 0 + azRow D F n 0*D = 0 := by
  rw [(azRowComm p n 0).eq,azRow,azNext,azAux,mul_zero,sub_add_cancel]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F) (C : H →L[ℂ] H)

def azCoeff (p : AzPair D F) (C : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (azCol p n).adjoint.comp ((repeatOp C).comp (azCol p 0))

theorem azCoeffBound (n : ℕ) : ‖azCoeff p C n‖ ≤ ‖C‖ := by
  have hb : ‖repeatOp C‖ ≤ ‖C‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have he : ‖‖C‖ • x‖ = ‖C‖ * ‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    rw [← he]
    apply lp.norm_mono (by simp)
    intro i
    rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact C.le_opNorm _
  unfold azCoeff
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine (mul_le_mul_of_nonneg_right (azColNorm p n) (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hb (azColNorm p 0) (norm_nonneg (azCol p 0)) (norm_nonneg C)).trans (mul_one _).le)

theorem azCoeffSum (n : ℕ) (x y : H) :
    HasSum (fun k => ⟪azRow D F n k x,C (azRow D F 0 k y)⟫_ℂ) ⟪x,azCoeff p C n y⟫_ℂ := by
  rw [azCoeff,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact lp.hasSum_inner (azCol p n x) (repeatOp C (azCol p 0 y))

theorem azCoeffZero : azCoeff p C 0 - D * azCoeff p C 0 * D = F*C*F := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have ad : D.adjoint = D := p.dstar
  have af : F.adjoint = F := p.fstar
  have h := azCoeffSum p C 0 x y
  rw [sub_apply,inner_sub_right,mul_apply_eq_comp,mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left D,ad,mul_apply_eq_comp,mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left F,af,← h.tsum_eq,h.summable.tsum_eq_zero_add]
  have t := (azCoeffSum p C 0 (D x) (D y)).tsum_eq
  simp only [azRow,pow_succ D,← mul_assoc,pow_zero,mul_one,mul_apply_eq_comp] at t ⊢
  rw [t,add_sub_cancel_right]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F) (C : H →L[ℂ] H)

theorem azCoeffSucc (n : ℕ) :
    azCoeff p C (n+1) - D * azCoeff p C (n+1) * D = azCoeff p C n * D - D * azCoeff p C n := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have ad : D.adjoint = D := p.dstar
  have h := (azCoeffSum p C (n+1) x y).add (azCoeffSum p C n (D x) y)
  have t := (azCoeffSum p C (n+1) (D x) (D y)).add (azCoeffSum p C n x (D y))
  have q : ⟪x,azCoeff p C (n+1) y⟫_ℂ + ⟪D x,azCoeff p C n y⟫_ℂ =
      ⟪D x,azCoeff p C (n+1) (D y)⟫_ℂ + ⟪x,azCoeff p C n (D y)⟫_ℂ := by
    rw [← h.tsum_eq,h.summable.tsum_eq_zero_add,← t.tsum_eq,
      ← inner_add_left,← mul_apply_eq_comp (azRow D F n 0),← add_apply,
      azRowHead p,zero_apply,inner_zero_left,zero_add]
    apply tsum_congr
    intro k
    rw [← inner_add_left,← inner_add_left,← mul_apply_eq_comp (azRow D F n (k+1)),
      ← add_apply,azRowSucc p,add_apply,mul_apply_eq_comp]
    have h0 : azRow D F 0 (k+1) y = azRow D F 0 k (D y) := by
      simp only [azRow,pow_succ,← mul_assoc,mul_apply_eq_comp]
    rw [h0]
  simp only [sub_apply,inner_sub_right,mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left D,← ContinuousLinearMap.adjoint_inner_left D,ad]
  linear_combination q

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F) (C : H →L[ℂ] H)

/-- Taylor coefficients of the operator pencil solved inside the unit disk. -/
def azSeries (p : AzPair D F) (C : H →L[ℂ] H) :
    FormalMultilinearSeries ℂ ℂ (H →L[ℂ] H) :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (azCoeff p C n)

theorem azRadius : 1 ≤ (azSeries p C).radius := by
  have h := (azSeries p C).le_radius_of_bound ‖C‖ (r := 1) (by
    intro n
    simpa only [azSeries,ContinuousMultilinearMap.norm_mkPiRing,NNReal.coe_one,one_pow,
      mul_one] using azCoeffBound p C n)
  simpa using h

def azSolution (p : AzPair D F) (C : H →L[ℂ] H) : ℂ → H →L[ℂ] H :=
  (azSeries p C).sum

theorem azBall {z : ℂ} (hz : ‖z‖ < 1) : z ∈ Metric.eball 0 (azSeries p C).radius := by
  rw [Metric.mem_eball]
  apply lt_of_lt_of_le _ (azRadius p C)
  rw [edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]
  exact hz

theorem azSolutionAnalytic : AnalyticOnNhd ℂ (azSolution p C) (Metric.ball 0 1) := by
  intro z hz
  apply ((azSeries p C).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (azRadius p C))).analyticOnNhd
  exact azBall p C (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

theorem azSolutionSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => z^n • azCoeff p C n) (azSolution p C z) := by
  simpa only [azSolution,azSeries,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using! (azSeries p C).hasSum (azBall p C hz)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F) (C : H →L[ℂ] H)

theorem azEquation {z : ℂ} (hz : ‖z‖ < 1) :
    azSolution p C z - D * azSolution p C z * D +
      z • (D * azSolution p C z - azSolution p C z * D) = F*C*F := by
  have h := azSolutionSum p C hz
  have l := (hasSum_nat_add_iff' 1).mpr (h.sub ((h.mul_left D).mul_right D))
  have r := ((h.mul_right D).sub (h.mul_left D)).const_smul z
  simp only [Finset.sum_range_one, pow_zero, one_smul, azCoeffZero p C] at l
  have hh : azSolution p C z - D * azSolution p C z * D - F*C*F =
      z • (azSolution p C z * D - D * azSolution p C z) := by
    apply l.unique
    convert r using 1
    funext n
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub,azCoeffSucc p C,
      mul_smul_comm,smul_mul_assoc,← smul_sub,smul_smul,pow_succ']
  rw [← neg_sub (azSolution p C z * D),smul_neg]
  rw [← hh]
  abel

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F)

theorem azEnergyComplex (p : AzPair D F) (z : ℂ) (x : H) :
    ‖x + z • D x‖^2 - ‖D x + z • x‖^2 = (1-‖z‖^2)*‖F x‖^2 := by
  have hi : ⟪x,D x⟫_ℂ = ⟪D x,x⟫_ℂ := by
    have ad : D.adjoint = D := p.dstar
    rw [← ContinuousLinearMap.adjoint_inner_right D,ad]
  rw [norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),inner_smul_right,
    inner_smul_right,hi,norm_smul,norm_smul,mul_pow,mul_pow,← azEnergy p.dstar p.fstar p.defect x]
  ring

theorem azVanish (p : AzPair D F) (x : H) :
    Tendsto (fun k : ℕ => (D^k) (F x)) atTop (𝓝 0) := by
  have h := (azSummable p 0 x).tendsto_atTop_zero
  have h0 (k : ℕ) : azRow D F 0 k x = (D^k) (F x) := by
    simp only [azRow,(p.comm.pow_right k).eq,mul_apply_eq_comp]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def,h0,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto _).comp h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable (p : AzPair D F)

theorem azHomogeneous (p : AzPair D F) (hi : Function.Injective (1 - D*D : H →L[ℂ] H))
    {z : ℂ} (hz : ‖z‖ < 1) (X : H →L[ℂ] H)
    (h : X - D*X*D + z • (D*X-X*D) = 0) : X = 0 := by
  have hin : Function.Injective F := by
    intro x y hxy
    apply hi
    rw [← p.defect,mul_apply_eq_comp,mul_apply_eq_comp,hxy]
  have hn : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hx : X + z • (D*X) = D*X*D + z • (X*D) := by
    rw [smul_sub] at h
    apply sub_eq_zero.mp
    rw [← h]
    abel
  let Y := X + z • (D*X)
  have hl (x : H) : ‖Y x‖^2 ≤ ‖Y (D x)‖^2 := by
    have hc : Y x = D (X (D x)) + z • X (D x) := by
      unfold Y
      rw [hx]
      rfl
    rw [hc]
    change _ ≤ ‖X (D x) + z • D (X (D x))‖^2
    exact sub_nonneg.mp ((azEnergyComplex p z (X (D x))).symm ▸
      mul_nonneg hn.le (sq_nonneg _))
  have hy (x : H) : X (F x) = 0 := by
    have hb (k : ℕ) : ‖Y (F x)‖^2 ≤ ‖Y ((D^k) (F x))‖^2 := by
      induction k with
      | zero => rw [pow_zero,one_apply_eq_self]
      | succ k ih =>
        rw [pow_succ' D,mul_apply_eq_comp]
        exact ih.trans (hl _)
    have ht := ((Y.continuous.tendsto _).comp (azVanish p x)).norm.pow 2
    have hc := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
    rw [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hc
    have he := azEnergyComplex p z (X (F x))
    change ‖Y (F x)‖^2 - _ = _ at he
    apply hin
    rw [map_zero]
    apply norm_eq_zero.mp
    by_contra hne
    have ht' := mul_pos hn (sq_pos_of_ne_zero hne)
    exact (not_lt_of_ge (sub_nonpos.mpr (hc.trans (sq_nonneg _)))) (he.symm ▸ ht')
  have hf : X * F = 0 := ContinuousLinearMap.ext hy
  rw [← star_eq_zero,star_mul,p.fstar] at hf
  apply star_eq_zero.mp
  apply ContinuousLinearMap.ext
  intro x
  apply hin
  rw [zero_apply,map_zero,← mul_apply_eq_comp,hf,zero_apply]

theorem azUnique (p : AzPair D F) (hi : Function.Injective (1 - D*D : H →L[ℂ] H))
    {z : ℂ} (hz : ‖z‖ < 1) {X Y : H →L[ℂ] H}
    (h : X - D*X*D + z • (D*X-X*D) = Y - D*Y*D + z • (D*Y-Y*D)) : X = Y := by
  apply sub_eq_zero.mp
  apply azHomogeneous p hi hz
  simp only [mul_sub,sub_mul,smul_sub] at h ⊢
  rw [← sub_eq_zero] at h
  rw [← h]
  abel

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

/-- Input along the imaginary diameter, supplied by the real subspace argument. -/
def AzInput (D F C : H →L[ℂ] H) (S : Set (H →L[ℂ] H)) : Prop :=
  ∀ t : ℝ, ∃ X ∈ StarSubalgebra.centralizer ℂ S,
    X - D*X*D + (Complex.I * t) • (D*X-X*D) = F*C*F

theorem azImaginaryFrequent :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 ∧ ∃ t : ℝ, z = Complex.I * t := by
  have ht : Tendsto (fun t : ℝ => Complex.I * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : Continuous (fun t : ℝ => Complex.I * t) := by fun_prop
      simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  apply ht.frequently
  have he : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    simpa only [Metric.mem_ball,dist_zero_right] using hz
  exact ((ht.eventually he).mono fun t h => ⟨h,t,rfl⟩).frequently

variable {C : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

theorem azSolutionCommutes (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) (b : H →L[ℂ] H)
    (hb : ∀ X ∈ StarSubalgebra.centralizer ℂ S, b*X = X*b) :
    EqOn (fun z => b * azSolution p C z) (fun z => azSolution p C z * b) (Metric.ball 0 1) := by
  have ha := azSolutionAnalytic p C
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => b) (Metric.ball 0 1) := analyticOnNhd_const
  apply (hc.mul ha).eqOn_of_preconnected_of_frequently_eq (ha.mul hc)
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self zero_lt_one)
  apply azImaginaryFrequent.mono
  rintro z ⟨hz,t,rfl⟩
  obtain ⟨X,hX,he⟩ := h t
  have hx := azUnique p hi hz ((azEquation p C hz).trans he.symm)
  rw [hx]
  exact hb X hX

theorem azSolutionMem (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) {z : ℂ} (hz : ‖z‖ < 1) :
    azSolution p C z ∈ StarSubalgebra.centralizer ℂ S := by
  have hm : z ∈ Metric.ball 0 1 := by simpa using hz
  rw [StarSubalgebra.mem_centralizer_iff]
  intro b hb
  exact ⟨azSolutionCommutes p hi h b (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).1) hm,
    azSolutionCommutes p hi h (star b) (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).2) hm⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {C : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

theorem azCoeffCommutes (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) (b : H →L[ℂ] H)
    (hb : ∀ X ∈ StarSubalgebra.centralizer ℂ S, b*X = X*b) (n : ℕ) :
    b * azCoeff p C n = azCoeff p C n * b := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) b
  let R := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip b
  have ha := (azSeries p C).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one (azRadius p C))
  have he : L ∘ (azSeries p C).sum =ᶠ[𝓝 0] R ∘ (azSeries p C).sum := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact azSolutionCommutes p hi h b hb hz
  have ht := ((L.comp_hasFPowerSeriesOnBall ha).hasFPowerSeriesAt.congr he).eq_formalMultilinearSeries
    (R.comp_hasFPowerSeriesOnBall ha).hasFPowerSeriesAt
  have ht' := congrArg (fun q : FormalMultilinearSeries ℂ ℂ (H →L[ℂ] H) =>
    q n (fun _ => 1)) ht
  change L (azSeries p C n (fun _ => 1)) = R (azSeries p C n (fun _ => 1)) at ht'
  simp only [azSeries,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const_one,one_smul] at ht'
  exact ht'

theorem azCoeffMem (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) (n : ℕ) :
    azCoeff p C n ∈ StarSubalgebra.centralizer ℂ S := by
  rw [StarSubalgebra.mem_centralizer_iff]
  intro b hb
  exact ⟨azCoeffCommutes p hi h b (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).1) n,
    azCoeffCommutes p hi h (star b) (fun X hX =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX b hb).2) n⟩

/-- Extend the imaginary-line equation to every parameter in the open complex unit disk. -/
theorem azExtend (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (h : AzInput D F C S) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ X ∈ StarSubalgebra.centralizer ℂ S, X - D*X*D + z • (D*X-X*D) = F*C*F :=
  ⟨azSolution p C z, azSolutionMem p hi h hz, azEquation p C hz⟩

end PureSW
end
