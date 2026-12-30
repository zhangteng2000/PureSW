import SWStart.Exchange

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def qv (T : H →L[ℂ] H) (x : H) : ℝ := RCLike.re ⟪x,T x⟫_ℂ

omit [CompleteSpace H] in
theorem qv_sub (T U : H →L[ℂ] H) (x : H) :
    qv (T-U) x = qv T x - qv U x := by simp only [qv,sub_apply,inner_sub_right,map_sub]

omit [CompleteSpace H] in
theorem qv_smul (r : ℝ) (T : H →L[ℂ] H) (x : H) : qv (r • T) x = r*qv T x := by
  change RCLike.re ⟪x,r • T x⟫_ℂ = _
  rw [← Complex.coe_smul,inner_smul_right]
  change ((r:ℂ) * ⟪x,T x⟫_ℂ).re = r * (⟪x,T x⟫_ℂ).re
  simp

omit [CompleteSpace H] in
theorem qv_neg (T : H →L[ℂ] H) (x : H) : qv (-T) x = -qv T x := by
  simp only [qv,neg_apply,inner_neg_right,map_neg]

omit [CompleteSpace H] in
theorem qv_one (x : H) : qv 1 x = ‖x‖^2 := inner_self_eq_norm_sq _

theorem qv_pull (a T : H →L[ℂ] H) (x : H) :
    qv (star a*T*a) x = qv T (a x) := by
  simp only [qv,mul_apply_eq_comp,← adj_pair]

omit [CompleteSpace H] in
theorem qv_abs (T : H →L[ℂ] H) (x : H) : |qv T x| ≤ ‖T‖*‖x‖^2 := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)).trans_eq (by ring)

theorem qv_proj {p : H →L[ℂ] H} (hs : star p = p) (hi : p*p = p) (x : H) :
    qv p x = ‖p x‖^2 := by
  rw [← qv_one,← qv_pull,hs,mul_one,hi]

theorem qv_zero {S : H →L[ℂ] H} (hs : star S = S) (h : ∀ x, qv S x = 0) : S = 0 := by
  have he : S.toLinearMap = (0 : H →L[ℂ] H).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪S x,x⟫_ℂ = ⟪(0 : H →L[ℂ] H) x,x⟫_ℂ
    rw [zero_apply,inner_zero_left,adj_pair,hs]
    have h' : (starRingEnd ℂ) ⟪x,S x⟫_ℂ = ⟪x,S x⟫_ℂ := by rw [inner_conj_symm,adj_pair,hs]
    apply Complex.ext
    · exact h x
    · have hi := congrArg Complex.im h'
      rw [Complex.conj_im] at hi
      exact (neg_eq_self.mp hi)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

theorem qv_squares (S : H →L[ℂ] H) (x : H) : 0 ≤ qv (star S*S) x := by
  simpa only [mul_one,qv_one] using ((sq_nonneg ‖S x‖).trans_eq
    ((qv_one (S x)).symm.trans (qv_pull S 1 x).symm))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : H →L[ℂ] H}

theorem positive_slice (hm : S ∈ commutantAlgebra R) (hs : star S = S)
    {x : H} (hx : 0 < qv S x) :
    ∃ p ∈ commutantAlgebra R, star p = p ∧ p*p = p ∧ p ≠ 0 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ y, δ * ‖p y‖^2 ≤ qv S (p y)) ∧
      ∃ a ∈ commutantAlgebra R, a*p = a ∧ star a*S*a = p := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have hn : 0 < ‖x‖^2 := by
    by_cases h : x = 0
    · simp [h,qv] at hx
    · exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)
  let δ := qv S x / ‖x‖^2 / 2
  have hδ : 0 < δ := half_pos (div_pos hx hn)
  let L := S - δ • 1
  have hl : IsSelfAdjoint L := by
    unfold L IsSelfAdjoint
    rw [star_sub,hs,star_smul,star_trivial,star_one]
  have hl' (t) (ht : t ∈ R) : Commute L t :=
    (commutant_iff.mp hm _ ht).sub_left ((Commute.one_left _).smul_left δ)
  have hpos (T : H →L[ℂ] H) (ht : 0 ≤ T) (y) : 0 ≤ qv T y := by
    have h := qv_squares (CFC.sqrt T) y
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ht] at h
  have hx' : 0 < qv L x := by
    rw [show L = S-δ • 1 from rfl,qv_sub,qv_smul,qv_one]
    unfold δ
    rw [div_right_comm,div_mul_cancel₀ _ hn.ne']
    linarith
  obtain ⟨p,hp,hi,h₁,h₂,hc⟩ := support_for_sign L
  have hpm : p ∈ commutantAlgebra R := commutant_iff.mpr fun t ht =>
    hc t (hl' t ht) (hl' _ (star_mem ht))
  have hpn : p ≠ 0 := by
    intro h
    rw [h,zero_mul] at h₁
    rw [← CFC.posPart_sub_negPart L hl,← h₁,zero_sub,qv_neg] at hx'
    exact (not_lt_of_ge (neg_nonpos.mpr (hpos _ (CFC.negPart_nonneg L) x))) hx'
  have h₃ : L⁺*p = L⁺ := by
    have hh := congrArg star h₁
    rwa [star_mul,hp,(CFC.posPart_nonneg _).isSelfAdjoint.star_eq] at hh
  have he : p*S*p = L⁺ + δ • p := by
    have hh : p*L = L⁺ := by
      calc
        _ = p * (L⁺-L⁻) := by rw [CFC.posPart_sub_negPart L hl]
        _ = _ := by rw [mul_sub,h₁,h₂,sub_zero]
    calc
      _ = p*(L+δ • 1)*p := by unfold L; rw [sub_add_cancel]
      _ = _ := by rw [mul_add,hh,mul_smul_comm,mul_one,add_mul,h₃,smul_mul_assoc,hi]
  refine ⟨p,hpm,hp,hi,hpn,⟨δ,hδ,fun y => ?_⟩,?_⟩
  · rw [← qv_pull,hp,he,← qv_proj hp hi]
    have hq : qv (L⁺ + δ • p) y = qv L⁺ y + qv (δ • p) y := by
      simp only [qv,add_apply,inner_add_right,map_add]
    rw [hq,qv_smul]
    exact le_add_of_nonneg_left (hpos _ (CFC.posPart_nonneg _) y)
  let W := δ • (1 : H →L[ℂ] H) + L⁺
  have hW : IsStrictlyPositive W :=
    (IsStrictlyPositive.smul hδ (by cfc_tac : IsStrictlyPositive (1 : H →L[ℂ] H))).add_nonneg
      (CFC.posPart_nonneg _)
  have hw : p*S*p = W*p := by unfold W; rw [add_mul,smul_mul_assoc,one_mul,h₃,add_comm,he]
  obtain ⟨d,hd⟩ := (IsStrictlyPositive.sqrt W hW).isUnit
  let c := (↑d⁻¹ : H →L[ℂ] H)
  have cs : star c = c := by
    have h1 : (d: H →L[ℂ] H)*c = 1 := d.mul_inv
    have h2 := congrArg star h1
    rw [star_mul,hd,(CFC.sqrt_nonneg W).isSelfAdjoint.star_eq,star_one,← hd] at h2
    calc
      star c = star c * ((d: H →L[ℂ] H)*c) := by rw [h1,mul_one]
      _ = c := by rw [← mul_assoc,h2,one_mul]
  have comm (t : H →L[ℂ] H) (ht : Commute W t) : Commute c t := by
    apply Commute.units_inv_left
    rw [hd]
    exact ht.cfcₙ_nnreal NNReal.sqrt
  have cm : c ∈ commutantAlgebra R := commutant_iff.mpr fun t ht =>
    comm t (((Commute.one_left _).smul_left δ).add_left ((hl' t ht).cfcₙ_real (·⁺ : ℝ → ℝ)))
  have cp : Commute c p :=
    comm p (((Commute.one_left _).smul_left δ).add_left (show Commute L⁺ p from h₃.trans h₁.symm))
  have cc : c*W*c = 1 := by
    rw [← CFC.sqrt_mul_sqrt_self W hW.nonneg,← hd,← mul_assoc,
      show c*(d : H →L[ℂ] H) = 1 from d.inv_mul,one_mul]
    exact d.mul_inv
  refine ⟨p*c,(commutantAlgebra R).mul_mem hpm cm,by rw [mul_assoc,cp.eq,← mul_assoc,hi],?_⟩
  rw [star_mul,cs,hp,← mul_assoc,mul_assoc c p S,mul_assoc c _ p,hw,
    ← mul_assoc,mul_assoc _ p c,← cp.eq,← mul_assoc,cc,one_mul]

end PureSW
end