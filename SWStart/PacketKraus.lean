import SWStart.KrausFinite
import SWStart.ModularFlow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

omit [DecidableEq ι]

/-- For a supported test operator, the compressed error controls the whole
commutator as soon as the Kraus family preserves the test's squared norm. -/
theorem rad_packet_remove_support
    (hs : star e = e) (he : e*a = a) {v : ι → H →L[ℂ] H}
    (hu : (∑ i, star (v i)*v i) = 1)
    (h : ⟪x,krAverage v (star a*a) x⟫_ℂ = ⟪x,(star a*a) x⟫_ℂ) :
    (∑ i, ‖(v i*a-a*v i) x‖^2)^2 ≤
      4*‖a x‖^2*(∑ i, ‖e ((v i*a-a*v i) x)‖^2) := by
  let z (i : ι) := a (v i x)
  let y (i : ι) := e ((v i*a-a*v i) x)
  have hsq (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have h₂ : (∑ i, ‖z i‖^2) = ‖a x‖^2 := by
    have hh := h
    rw [krAverage_pair] at hh
    simp only [mul_apply_eq_comp,← adj_pair] at hh
    simpa only [z,Complex.re_sum,hsq] using congrArg Complex.re hh
  have h₁ (i : ι) : (⟪y i,z i⟫_ℂ).re = (⟪v i (a x),a (v i x)⟫_ℂ).re - ‖z i‖^2 := by
    unfold y z
    rw [adj_pair,hs,← mul_apply_eq_comp e,he,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      inner_sub_left,Complex.sub_re,hsq]
  have h₃ : (∑ i, ‖(v i*a-a*v i) x‖^2) ≤ 2*(∑ i, ‖z i‖*‖y i‖) := by
    rw [krAverage_energy hu h,krAverage_pair,Complex.re_sum,← h₂,← mul_sub,
      ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    rw [← neg_sub,← h₁ i,mul_comm]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have h₄ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖z i‖) (fun i => ‖y i‖)
  rw [h₂] at h₄
  refine (pow_le_pow_left₀ (by positivity) h₃ 2).trans ?_
  rw [mul_pow,show (2 : ℝ)^2 = 4 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ (by norm_num)

theorem rad_packet_support_young
    (hs : star e = e) (he : e*a = a) {v : ι → H →L[ℂ] H}
    (hu : (∑ i, star (v i)*v i) = 1)
    (h : ⟪x,krAverage v (star a*a) x⟫_ℂ = ⟪x,(star a*a) x⟫_ℂ) (t : ℝ) :
    2*t*(∑ i, ‖(v i*a-a*v i) x‖^2) ≤ t^2 +
      4*‖a x‖^2*(∑ i, ‖e ((v i*a-a*v i) x)‖^2) := by
  nlinarith only [rad_packet_remove_support hs he hu h,
    sq_nonneg (t-(∑ i, ‖(v i*a-a*v i) x‖^2))]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem rad_packet_center_zero {z : H} (hz : z ∈ krCenterSpace R x) :
    saDefect R x z = 0 := by
  refine closure_minimal (s := (krRange (R ⊓ commutantAlgebra R) x : Set H))
    (t := {y | saDefect R x y = 0}) ?_
    (isClosed_eq (saDefect R x).continuous continuous_const) hz
  rintro _ ⟨b,rfl⟩
  have h₁ : star b.val ∈ R := star_mem (show b.val ∈ R from b.property.1)
  have h₂ : star b.val ∈ commutantAlgebra R :=
    star_mem (show b.val ∈ commutantAlgebra R from b.property.2)
  have h := (saDefect_left x h₁).symm.trans (saDefect_right x h₂)
  rw [star_star,sub_apply,add_apply,one_apply_eq_self] at h
  change saDefect R x (b.val x) = 0
  rw [sub_eq_add_neg] at h
  have hh := add_left_cancel h
  have h₀ := congrArg norm ((congrArg (fun y => saDefect R x (b.val x) + y) hh.symm).trans
    (add_neg_cancel _))
  rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_zero] at h₀
  exact norm_eq_zero.mp (by linarith only [h₀])

theorem StandardModular.rad_packet_back (d : StandardModular R x)
    (a : H →L[ℂ] H) (t : ℝ) :
    (d.m.U (-t) * a * d.m.U t) x = d.m.U (-t) (a x) := by
  rw [mul_apply_eq_comp,d.U_fixed,mul_apply_eq_comp]

theorem StandardModular.rad_packet_gap (d : StandardModular R x)
    (a : H →L[ℂ] H) (t : ℝ) {z : H} (hz : z ∈ krCenterSpace R x) :
    ‖saDefect R x (a x)‖ ≤ dist ((d.m.U (-t) * a * d.m.U t) x) z := by
  have he := rad_packet_center_zero hz
  have hf := d.m.U_fixed he (-t)
  rw [d.rad_packet_back,dist_eq_norm,← hf,← map_sub,unitary_preserves_norm (d.m.unitary _)]
  have h := (saDefect R x).le_opNorm (a x-z)
  rw [map_sub,he,sub_zero] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (saDefect_bound _ _))

theorem StandardModular.rad_packet_back_mem (d : StandardModular R x)
    (ha : a ∈ R) (t : ℝ) : d.m.U (-t) * a * d.m.U t ∈ R := by
  have h := d.stable (-t) a ha
  rwa [d.m.star_U,neg_neg] at h

theorem StandardModular.rad_packet_back_cont (d : StandardModular R x)
    (a : H →L[ℂ] H) :
    Continuous (fun t => (d.m.U (-t) * a * d.m.U t) x) := by
  simp only [d.rad_packet_back]
  exact (d.m.U_cont d.dense_F (a x)).comp continuous_neg
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

/-- A single state-preserving Kraus family suffices on a compact parameter
set. Its image at each parameter is close to some central vector. -/
theorem StandardModular.rad_packet_compact_kraus (d : StandardModular R x)
    (T : ℝ → H →L[ℂ] H) (hm : ∀ t, T t ∈ R)
    (hc : Continuous (fun t => T t x)) (M : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (v : Fin n → H →L[ℂ] H) (τ : Fin n → Fin n), (∀ i, v i ∈ R) ∧
      (∑ i, star (v i)*v i) = 1 ∧ Function.Involutive τ ∧
      (∀ i, d.j.J (v i x) = v (τ i) x) ∧
      KrMean R x (krAverage v) ∧ ∀ t ∈ Icc (-M) M,
        ∃ z ∈ krCenterSpace R x, dist (krAverage v (T t) x) z < ε := by
  classical
  let O (i : ℝ) := (fun t => T t x) ⁻¹' Metric.ball (T i x) (ε/2)
  have ho (i : ℝ) : IsOpen (O i) := Metric.isOpen_ball.preimage hc
  have hcov : Icc (-M) M ⊆ ⋃ i, O i := by
    intro t _
    exact mem_iUnion.mpr ⟨t,Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover O ho hcov
  obtain ⟨n,v,τ,hv,hu,hi,hj,hs,ht⟩ :=
    d.kraus_finite (fun i : F => T i.val) (fun _ => hm _) (half_pos hε)
  have hK : KrMean R x (krAverage v) := ⟨⟨Fin n,inferInstance,v,hv,hu,rfl⟩,hs⟩
  refine ⟨n,v,τ,hv,hu,hi,hj,hK,?_⟩
  intro t h
  obtain ⟨i,h₁,h₂⟩ := mem_iUnion₂.mp (hF h)
  have hd : dist (T t x) (T i x) < ε/2 := h₂
  refine ⟨krCenterProj R x (T i x),(krCenterSpace R x).starProjection_apply_mem _,?_⟩
  apply (dist_triangle _ (krAverage v (T i) x) _).trans_lt
  exact (add_lt_add ((hK.dist (hm t) (hm i)).trans_lt hd) (ht ⟨i,h₁⟩)).trans_eq (add_halves ε)

theorem rad_packet_distance {n : ℕ} {v : Fin n → H →L[ℂ] H}
    (h : KrMean R x (krAverage v)) (hu : (∑ i, star (v i)*v i) = 1) (ha : a ∈ R) :
    dist (a x) (krAverage v a x)^2 ≤ ∑ i, ‖(v i*a-a*v i) x‖^2 := by
  have hs : star a*a ∈ R := R.mul_mem (show star a ∈ R from star_mem ha) ha
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h.contract ha) 2
  rw [krAverage_energy hu (h.invariant _ hs),dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
  change ‖a x‖^2 - 2*(⟪a x,krAverage v a x⟫_ℂ).re + ‖krAverage v a x‖^2 ≤ _
  linarith only [ht]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

/-- A nonzero modular defect forces strictly positive compressed
commutator energy on every compact time interval. The lower bound can be
chosen before the interval and its approximating Kraus family. -/
theorem StandardModular.rad_packet_lower (d : StandardModular R x)
    (ha : a ∈ R) (hs : star e = e) (he : e*a = a)
    (hflow : ∀ t, Commute (d.m.U t) e) (hd : saDefect R x (a x) ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℝ,
    ∃ (n : ℕ) (v : Fin n → H →L[ℂ] H) (τ : Fin n → Fin n), (∀ i, v i ∈ R) ∧
      (∑ i, star (v i)*v i) = 1 ∧ Function.Involutive τ ∧
      (∀ i, d.j.J (v i x) = v (τ i) x) ∧ ∀ t ∈ Icc (-M) M,
        γ ≤ ∑ i, ‖e ((v i*(d.m.U (-t)*a*d.m.U t)-(d.m.U (-t)*a*d.m.U t)*v i) x)‖^2 := by
  let ρ := ‖saDefect R x (a x)‖/2
  have hρ : 0 < ρ := half_pos (norm_pos_iff.mpr hd)
  refine ⟨(ρ^2)^2/(4*‖a x‖^2+1),by positivity,?_⟩
  intro M
  let T (t : ℝ) := d.m.U (-t)*a*d.m.U t
  obtain ⟨n,v,τ,hv,hu,hi,hj,hK,ht⟩ :=
    d.rad_packet_compact_kraus T (d.rad_packet_back_mem ha) (d.rad_packet_back_cont a) M hρ
  refine ⟨n,v,τ,hv,hu,hi,hj,?_⟩
  intro t h
  obtain ⟨z,hz,hclose⟩ := ht t h
  have hgap : ‖saDefect R x (a x)‖ ≤ dist (T t x) z := d.rad_packet_gap a t hz
  have hdist : ρ ≤ dist (T t x) (krAverage v (T t) x) := by
    have htri := dist_triangle (T t x) (krAverage v (T t) x) z
    unfold ρ at *
    linarith only [htri,hgap,hclose]
  have hmem : T t ∈ R := d.rad_packet_back_mem ha _
  have h₁ := (pow_le_pow_left₀ hρ.le hdist 2).trans (rad_packet_distance hK hu hmem)
  have hsup : e*T t = T t := by
    unfold T
    rw [← mul_assoc,← mul_assoc,← (hflow (-t)).eq,mul_assoc (d.m.U (-t)),he]
  have h₂ := rad_packet_remove_support hs hsup hu (hK.invariant _
    (R.mul_mem (show star (T t) ∈ R from star_mem hmem) hmem))
  have hnorm : ‖T t x‖ = ‖a x‖ := by
    unfold T
    rw [d.rad_packet_back,unitary_preserves_norm (d.m.unitary _)]
  rw [hnorm] at h₂
  apply (div_le_iff₀ (by positivity : 0 < 4*‖a x‖^2+1)).mpr
  refine ((pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans h₂).trans ?_
  rw [mul_comm (4*‖a x‖^2)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
end PureSW
end
