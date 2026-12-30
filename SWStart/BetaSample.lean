import SWStart.BetaFilter
import SWStart.BetaTest
import SWStart.PacketFinish
import SWStart.PacketSignal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

theorem BetaSource.rad_act_supported (h : BetaSource d e)
    (t : ℝ) (ha : a ∈ 𝓑) (hs : e*a=a) : e*h.act t a = h.act t a := by
  have he := h.outside t ha
  rw [sub_mul,one_mul,sub_mul,one_mul,hs,sub_self] at he
  exact (sub_eq_zero.mp he).symm

theorem BetaSource.rad_sample (h : BetaSource d e) (ha : a ∈ 𝓑)
    (C : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type) [Fintype J] (s : J → ℝ) (y : J → H →L[ℂ] H),
      (∀ i, y i ∈ 𝓑) → (∀ i, e*y i=y i) →
      ‖∑ i, star (y i)*y i‖ ≤ C →
      ‖∑ i, (Real.exp (s i))^2 • h.act (s i) (y i*star (y i))‖ ≤ C →
      (∑ i, ‖radFreq d.j (Real.exp (s i)) x (y i)‖^2) ≤ δ →
      (∑ i, ‖(y i*a-h.act (-(s i)) a*y i) x‖^2) < ε := by
  obtain ⟨δ,hd,ht⟩ := d.rad_packet h.unit ha h.central C hε
  refine ⟨δ,hd,?_⟩
  intro J _ s y hy hs hc hr hf
  have hb (i : J) : y i*star (y i) ∈ 𝓑 :=
    (𝓑).mul_mem (hy i) (show star (y i) ∈ 𝓑 from star_mem (hy i))
  have he (i : J) : e*(y i*star (y i)) = y i*star (y i) := by rw [← mul_assoc,hs]
  have hl (i : J) : FreqLink 𝓑 d.j x e (Real.exp (s i))⁻¹ a (h.act (-s i) a) := by
    simpa only [Real.exp_neg] using h.link (-s i) ha
  have hn (i : J) : ∃ K f, RadNormal 𝓑 d.j x e (Real.exp (s i))⁻¹ K f := by
    simpa only [Real.exp_neg] using h.normal (-s i)
  have hc' : ‖∑ i, star (y i)*e*y i‖ ≤ C := by
    simpa only [mul_assoc,hs] using hc
  have hd' (i : J) : e ((y i*a - h.act (-s i) a*y i) x) =
      (y i*a-h.act (-s i) a*y i) x := by
    rw [← mul_apply_eq_comp,mul_sub,← mul_assoc,hs,← mul_assoc,
      (h.central.comm _ (h.mem (-s i) ha)).eq,mul_assoc,hs]
  have ht' := ht J (fun i => Real.exp (s i)) y (fun i => h.act (-s i) a)
    (fun i => h.act (s i) (y i*star (y i))) (fun i => Real.exp_pos _) hy
    (fun i => h.mem _ ha) (fun i => h.mem _ (hb i))
    (fun i => h.rad_act_supported _ (hb i) (he i)) hl
    (fun i => h.link _ (hb i)) hn hc' hr hf
  simpa only [hd'] using ht'
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

omit [DecidableEq ι] in
theorem BetaSource.rad_sample_row (h : BetaSource d e) (hC : 0 ≤ C)
    (s : ι → ℝ) {y : ι → H →L[ℂ] H} (hy : ∀ i, y i ∈ 𝓑)
    (hr : ∀ z, (∑ i, (Real.exp (s i))^2 * ‖star (h.act (s i) (y i)) z‖^2) ≤ C * ‖z‖^2) :
    ‖∑ i, (Real.exp (s i))^2 • h.act (s i) (y i*star (y i))‖ ≤ C := by
  classical
  let T (i : ι) := (Real.exp (s i):ℂ) • star (h.act (s i) (y i))
  have ht (i : ι) : star (T i)*T i =
      (Real.exp (s i))^2 • h.act (s i) (y i*star (y i)) := by
    rw [h.map_mul _ (hy i) (show star (y i) ∈ 𝓑 from star_mem (hy i)),h.map_star _ (hy i)]
    simp only [T,star_smul,Complex.star_def,Complex.conj_ofReal,star_star,smul_mul_assoc,
      mul_smul_comm,smul_smul,← Complex.ofReal_mul,Complex.coe_smul,star_trivial,sq]
  simp only [← ht]
  apply radOperatorNorm _ hC
  intro z
  simp only [T,smul_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact hr z

theorem BetaSource.rad_sample_narrow (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ∀ (J : Type) [Fintype J] (s : J → ℝ) (y : J → H →L[ℂ] H),
      (∀ i, y i ∈ 𝓑) → (∀ i, e*y i=y i) →
      (∀ i, AzBand d.m (Metric.closedBall (s i) δ) (y i x)) →
      (∀ z, (∑ i, ‖y i z‖^2) ≤ C * ‖z‖^2) →
      (∀ z, (∑ i, (Real.exp (s i))^2 * ‖star (h.act (s i) (y i)) z‖^2) ≤ C * ‖z‖^2) →
      (∑ i, ‖(y i*a-h.act (-(s i)) a*y i) x‖^2) < ε := by
  classical
  obtain ⟨t,ht,he⟩ := h.rad_sample ha C hε
  let f (s : ℝ) := (Real.exp s - Real.exp (-s))^2 * C
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨r,hr,hcont⟩ := Metric.continuousAt_iff.mp hf t ht
  refine ⟨r/2,half_pos hr,?_⟩
  intro δ hδ hδ' J _ s y hy hs hb hcol hrow
  refine he J s y hy hs (radOperatorNorm y hC hcol) (h.rad_sample_row hC s hy hrow) ?_
  have hd : dist δ 0 < r := by
    rw [dist_zero_right,Real.norm_of_nonneg hδ.le]
    exact hδ'.trans_lt (half_lt_self hr)
  have hs' := hcont hd
  rw [show f 0 = 0 by simp [f],dist_zero_right] at hs'
  have hcol' := hcol x
  rw [h.unit,one_pow,mul_one] at hcol'
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (d.rad_packet_band_error (hy i).1 hδ.le (hb i)) 2).trans ?_
  simp only [mul_pow,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hcol' (sq_nonneg _)).trans ((le_abs_self (f δ)).trans hs'.le)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

theorem BetaSource.rad_sample_weighted (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ∀ (J : Type) [Fintype J] (s q : J → ℝ) (y : J → H →L[ℂ] H),
      (∀ i, 0 ≤ q i) → (∀ i, y i ∈ 𝓑) → (∀ i, e*y i=y i) →
      (∀ i, AzBand d.m (Metric.closedBall (s i) δ) (y i x)) →
      (∀ z, (∑ i, q i * ‖y i z‖^2) ≤ C * ‖z‖^2) →
      (∀ z, (∑ i, q i * ((Real.exp (s i))^2 * ‖star (h.act (s i) (y i)) z‖^2)) ≤ C * ‖z‖^2) →
      (∑ i, q i * ‖(y i*a-h.act (-(s i)) a*y i) x‖^2) < ε := by
  obtain ⟨ρ,hρ,ht⟩ := h.rad_sample_narrow ha hC hε
  refine ⟨ρ,hρ,?_⟩
  intro δ hd hd' J _ s q y hq hy hs hb hc hr
  let c (i : J) : ℂ := (Real.sqrt (q i) : ℂ)
  let f (i : J) := c i • y i
  have hv (i : J) (z : H) : ‖c i • z‖^2 = q i * ‖z‖^2 := by
    rw [norm_smul,mul_pow,show c i = (Real.sqrt (q i):ℂ) from rfl,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hq i)]
  have hf (i : J) : f i ∈ 𝓑 := (𝓑).smul_mem (hy i) _
  have hf' (i : J) : e*f i = f i := by unfold f; rw [mul_smul_comm,hs]
  have hband (i : J) : AzBand d.m (Metric.closedBall (s i) δ) (f i x) := by
    unfold f
    rw [smul_apply]
    exact azScaleBand (hb i) _
  have hcol (z : H) : (∑ i, ‖f i z‖^2) ≤ C * ‖z‖^2 := by
    simpa only [f,smul_apply,hv] using hc z
  have hrow (z : H) :
      (∑ i, (Real.exp (s i))^2 * ‖star (h.act (s i) (f i)) z‖^2) ≤ C * ‖z‖^2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hr z)
    intro i _
    have hstar : star (c i) = c i := by simp [c]
    rw [show f i = c i • y i from rfl,h.map_smul _ (hy i),star_smul,hstar,smul_apply,hv,
      mul_left_comm]
  have he := ht δ hd hd' J s f hf hf' hband hcol hrow
  simpa only [f,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_apply,hv] using he
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Set (H →L[ℂ] H)} {x : H} 
  {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}
  {e a b : H →L[ℂ] H} {C δ ε : ℝ}
local notation "𝓡" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓡 x

open MeasureTheory

/-- A sampled row bound for the individually translated operators, with
the input and output estimates both in normalized weights. -/
def BetaMovingRow (h : BetaSource d e) (Y : ℝ → H →L[ℂ] H) (L C : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (s q : J → ℝ), (∀ i, 0 ≤ q i) →
    (∀ z, (∑ i, q i * ‖star (Y (s i)) z‖^2) ≤ L * ‖z‖^2) →
    ∀ z, (∑ i, q i * ((Real.exp (s i))^2 *
      ‖star (h.act (s i) (Y (s i))) z‖^2)) ≤ C * ‖z‖^2

theorem BetaSource.rad_response_cont (h : BetaSource d e) (ha : a ∈ 𝓑)
    {Y : ℝ → H →L[ℂ] H} (hy : Continuous Y) :
    Continuous (fun s => (Y s*a-h.act (-s) a*Y s) x) := by
  have hc : Continuous (fun s : ℝ => (-s,Y s x)) :=
    continuous_neg.prodMk (hy.clm_apply continuous_const)
  simp only [sub_apply,mul_apply_eq_comp]
  exact (hy.clm_apply continuous_const).sub ((h.family ha).joint.comp hc)

theorem BetaSource.rad_response_bound (h : BetaSource d e) (ha : a ∈ 𝓑)
    {Y : ℝ → H →L[ℂ] H} {L : ℝ} (hy : ∀ s, ‖Y s‖ ≤ L) :
    ∃ B : ℝ, ∀ s, ‖(Y s*a-h.act (-s) a*Y s) x‖ ≤ B := by
  refine ⟨L*‖a x‖ + ‖a‖*(L*‖x‖),fun s => ?_⟩
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  apply (norm_sub_le _ _).trans
  have hn (y : H) : ‖Y s y‖ ≤ L*‖y‖ := ((Y s).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hy s) (norm_nonneg _))
  refine add_le_add (hn _) (((h.act (-s) a).le_opNorm _).trans ?_)
  rw [h.norm_act _ ha]
  exact mul_le_mul_of_nonneg_left (hn x) (norm_nonneg _)
end PureSW
end
