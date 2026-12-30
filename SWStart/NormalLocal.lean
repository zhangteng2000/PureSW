import SWStart.Normalization
import SWStart.FrequencyOrbit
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {w z : H →L[ℂ] H} {K t m : ℝ}

def radLocalUnit (z : H →L[ℂ] H) (x : H) : H := ‖z x‖⁻¹ • z x

theorem StandardModular.radLocalUnit_props
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hz : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) z)
    (hn : z ≠ 0) :
    let y := radLocalUnit z x
    ‖y‖ = 1 ∧ z x = ‖z x‖ • y ∧ d.j.J y = y ∧ (∀ s, d.m.U s y = y) := by
  intro y
  have h : z x ≠ 0 := by
    intro h
    exact hn (radNormal_ext d.codense hz.mem.1
      (StarSubalgebra.centralizer ℂ S).zero_mem h)
  have h₁ := norm_pos_iff.mpr h
  have h₂ := d.radCentral_fixed hx hz.toRadCentral
  have h₃ := (d.center_sa_iff hx hz.mem hz.self).mpr hz.comm
  unfold y radLocalUnit
  refine ⟨?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h₁.ne']
  · rw [smul_inv_smul₀ h₁.ne']
  · rw [map_smul,h₂]
  · intro s
    rw [← Complex.coe_smul,map_smul,d.m.U_fixed h₃,Complex.coe_smul]

theorem RadFreqSequence.to_radSupply_on
    (hz : RadCentralProj B z) (hy : z x = ‖z x‖ • y)
    (h : RadFreqSequence B j y r m) :
    ∃ v : ℕ → H →L[ℂ] H, (∀ n, v n ∈ B) ∧ (∀ n, z*v n = v n) ∧
      (∀ n, ‖v n‖ ≤ 1) ∧ (∀ n, m*‖z x‖^2 ≤ ‖v n x‖^2) ∧
      Tendsto (fun n => ‖v n x - r • j.J (star (v n) x)‖) atTop (𝓝 0) := by
  obtain ⟨u,hu,hb,hm,hf⟩ := h
  have hs (T : H →L[ℂ] H) : T (z x) = ‖z x‖ • T y := by
    conv_lhs => rw [hy]
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  refine ⟨fun n => u n*z,fun n => B.mul_mem (hu n) hz.mem,?_,?_,?_,?_⟩
  · intro n
    rw [← mul_assoc,(hz.comm _ (hu n)).eq,mul_assoc,hz.idem]
  · exact fun n => (norm_mul_le _ _).trans (mul_le_one₀ (hb n) (norm_nonneg _)
      (projection_contracts hz.self hz.idem))
  · intro n
    rw [mul_apply_eq_comp,hs,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,
      mul_comm m]
    exact mul_le_mul_of_nonneg_left (hm n) (sq_nonneg _)
  · have he := hf.const_mul ‖z x‖
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards with n
    have hc := hz.comm _ (show star (u n) ∈ B from star_mem (hu n))
    rw [star_mul,hz.self,hc.eq,mul_apply_eq_comp,mul_apply_eq_comp,
      hs,hs,map_smul,smul_comm r ‖z x‖,← smul_sub,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {w z : H →L[ℂ] H} {K t m : ℝ}

/-- Data on one normalized central corner. The vector of the two squares
need only have a bounded projection onto the invariant vectors. -/
def RadCornerSource (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H)
    (U : ℝ → H →L[ℂ] H) (y : H) (r c t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : H →L[ℂ] H,
    (∀ s, U s * a * star (U s) ∈ B) ∧
    c ≤ ‖a y‖^2 ∧ ‖a y-r • j.J (star a y)‖^2 ≤ δ ∧
    ∃ Y ∈ commutantAlgebra B, ‖Y‖ ≤ t/2 ∧ (∀ s, U s (Y y) = Y y) ∧
      ∀ w, (∀ s, U s w = w) → ⟪w,(star a*a+a*star a) y⟫_ℂ = ⟪w,Y y⟫_ℂ

set_option maxHeartbeats 620000 in
theorem StandardModular.radSupply_from_corner
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (hr : 0 < r) {c : ℝ} (hc : 0 < c) (ht : 2 ≤ t) :
    let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
    (∀ z, RadCentralProj B z → e*z = z → z ≠ 0 →
      RadCornerSource B d.j d.m.U (radLocalUnit z x) r c t) →
    RadSupply B d.j x e r (radFreqMass (c/4) t) := by
  intro B h z hz he hn
  obtain ⟨hy,hzx,hj,hU⟩ := d.radLocalUnit_props hx hz hn
  apply RadFreqSequence.to_radSupply_on hz hzx
  apply radFreq_choose
  intro ε hε
  let y := radLocalUnit z x
  have hm (b : H →L[ℂ] H) (hb : b ∈ B) : d.j.mirror b ∈ commutantAlgebra B :=
    commutant_iff.mpr fun _ ha => commutant_iff.mp (d.mirror_left b hb.1) _ ha.1
  have hrec : ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) (a : α → H →L[ℂ] H),
      (∀ n, a n ∈ B) → ∀ Y ∈ commutantAlgebra B, ‖Y‖ ≤ t/2 →
      Y y ∈ closure (convexHull ℝ (range (fun i => (star (a i)*a i + a i*star (a i)) y))) →
      (∀ n, c ≤ ‖a n y‖^2) → ∀ q : ℝ, 0 < q → q ≤ r →
      (∀ n, ‖a n y-q • d.j.J (star (a n) y)‖^2 ≤ δ) →
      ∃ U ∈ B, ‖U‖ ≤ 1 ∧ radFreqMass (c/4) t ≤ ‖U y‖^2 ∧ ‖radFreq d.j q y U‖ < ε := by
    have hB : B = StarSubalgebra.centralizer ℂ (insert
        (stableProjection (StarSubalgebra.centralizer ℂ S) x) S) := stableAlgebra_centralizer S x
    rw [hB] at hm ⊢
    exact radFreq_orbit_recover hm hj hy hc ht hε r
  obtain ⟨δ,hd,hrec'⟩ := hrec
  obtain ⟨a,ha,hmass,hf,Y,hY,hY',hv,hw⟩ := h z hz he hn δ hd
  let A (s : ℝ) := d.m.U s * a * star (d.m.U s)
  have h₁ (s : ℝ) : ‖A s y‖ = ‖a y‖ :=
    (radFreq_transport (d.m.unitary s) (hU s) (d.J_U s) a r).1
  have h₂ (s : ℝ) : ‖radFreq d.j r y (A s)‖ = ‖radFreq d.j r y a‖ :=
    (radFreq_transport (d.m.unitary s) (hU s) (d.J_U s) a r).2.1
  have h₃ (s : ℝ) : (star (A s)*A s + A s*star (A s)) y =
      d.m.U s ((star a*a+a*star a) y) :=
    (radFreq_transport (d.m.unitary s) (hU s) (d.J_U s) a r).2.2
  refine hrec' ℝ A ha Y hY hY' ?_ ?_ r hr le_rfl ?_
  · have hmul (s t : ℝ) : ∃ u, d.m.U s*d.m.U t = d.m.U u :=
      ⟨s+t,(d.m.U_add d.dense_F s t).symm⟩
    simp_rw [h₃]
    exact radFreq_orbit_projection d.m.unitary hmul hv hw
  · intro s
    rw [h₁]
    exact hmass
  · intro s
    change ‖radFreq d.j r y (A s)‖^2 ≤ δ
    rw [h₂]
    exact hf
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {w z : H →L[ℂ] H} {K t m : ℝ}

variable [SeparableSpace H]

theorem StandardModular.radNormal_from_corner
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (hr : 0 < r) {c : ℝ} (hc : 0 < c) (ht : 2 ≤ t) :
    let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
    RadCentralProj B e →
    (∀ z, RadCentralProj B z → e*z = z → z ≠ 0 →
      RadCornerSource B d.j d.m.U (radLocalUnit z x) r c t) →
    ∃ v, RadNormal B d.j x e r (radNormalBound (radFreqMass (c/4) t)) v := by
  intro B he hs
  exact d.radNormal hx hr (radFreqMass_pos (show 0 < c/4 by positivity) t) he
    (d.radSupply_from_corner hx hr hc ht hs)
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {w z : H →L[ℂ] H} {K t m : ℝ}

theorem StandardModular.radCentral_flow
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1)
    (hz : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) z) (s : ℝ) :
    Commute (d.m.U s) z := by
  have hv := d.m.U_fixed ((d.center_sa_iff hx hz.mem hz.self).mpr hz.comm) s
  have he : d.m.U s * z * star (d.m.U s) = z := by
    apply radNormal_ext d.codense (d.stable _ _ hz.mem.1) hz.mem.1
    rw [mul_apply_eq_comp,d.m.star_U,d.U_fixed,mul_apply_eq_comp,hv]
  show d.m.U s * z = z*d.m.U s
  calc
    _ = d.m.U s*z*star (d.m.U s)*d.m.U s := by
      rw [mul_assoc (d.m.U s*z),(d.m.unitary s).1,mul_one]
    _ = _ := by rw [he]

theorem StandardModular.radLocalUnit_projection
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1)
    (hz : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) z)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hb : b ∈ commutantAlgebra (stableAlgebra (StarSubalgebra.centralizer ℂ S) x))
    (h₁ : ∀ s, d.m.U s (b x) = b x)
    (h₂ : ∀ w, (∀ s, d.m.U s w = w) → ⟪w,a x⟫_ℂ = ⟪w,b x⟫_ℂ) :
    let y := radLocalUnit z x
    (∀ s, d.m.U s (b y) = b y) ∧ ∀ w, (∀ s, d.m.U s w = w) → ⟪w,a y⟫_ℂ = ⟪w,b y⟫_ℂ := by
  intro y
  have hw (w : H) (hw : ∀ s, d.m.U s w = w) (s : ℝ) : d.m.U s (z w) = z w := by
    rw [← mul_apply_eq_comp,(d.radCentral_flow hx hz s).eq,mul_apply_eq_comp,hw]
  have he (T : H →L[ℂ] H) (hT : Commute T z) :
      T y = ((‖z x‖⁻¹:ℝ):ℂ) • z (T x) := by
    unfold y radLocalUnit
    rw [← Complex.coe_smul,map_smul,← mul_apply_eq_comp T z,hT.eq,mul_apply_eq_comp]
  rw [he b (commutant_iff.mp hb _ hz.mem),he a (hz.comm a ha).symm]
  constructor
  · intro s
    rw [map_smul,hw _ h₁]
  · intro w hf
    have h := h₂ _ (hw _ hf)
    rw [adj_pair,hz.self,adj_pair z,hz.self] at h
    rw [inner_smul_right,inner_smul_right,h]
end PureSW
end
