import SWStart.NormalDef
import SWStart.StableCentre
import SWStart.FrequencyColumns

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α : Type*} {l : Filter α} {f g : α → H →L[ℂ] H}
  {a b : H →L[ℂ] H}

theorem RadWOT.mono (hf : RadWOT l f a) {l' : Filter α} (h : l' ≤ l) :
    RadWOT l' f a := fun y z => (hf y z).mono_left h

theorem RadWOT.unique [l.NeBot] (ha : RadWOT l f a) (hb : RadWOT l f b) : a = b := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  exact fun w => tendsto_nhds_unique (ha v w) (hb v w)

theorem RadWOT.congr (hf : RadWOT l f a) (he : ∀ i, f i = g i) : RadWOT l g a :=
  fun y z => (hf y z).congr' (Eventually.of_forall fun i => by rw [he])

theorem RadWOT.mul_left (hf : RadWOT l f a) (b : H →L[ℂ] H) :
    RadWOT l (fun n => b*f n) (b*a) := by
  intro y z
  simpa only [adj_pair,star_star,mul_apply_eq_comp] using hf y (star b z)

theorem RadWOT.mul_right (hf : RadWOT l f a) (b : H →L[ℂ] H) :
    RadWOT l (fun n => f n*b) (a*b) := fun y z => hf (b y) z

theorem RadWOT.add (hf : RadWOT l f a) (hg : RadWOT l g b) :
    RadWOT l (fun n => f n + g n) (a+b) := by
  intro y z
  simpa only [add_apply,inner_add_right] using (hf y z).add (hg y z)

theorem RadWOT.star_limit (hf : RadWOT l f a) :
    RadWOT l (fun n => star (f n)) (star a) := by
  intro y z
  simpa only [Complex.star_def,inner_conj_symm,adj_pair] using (hf z y).star

theorem RadWOT.self [l.NeBot] (hf : RadWOT l f a)
    (he : ∀ i, star (f i) = f i) : star a = a :=
  (hf.star_limit.congr he).unique hf

theorem RadWOT.qv_limit (hf : RadWOT l f a) (y : H) :
    Tendsto (fun n => qv (f n) y) l (𝓝 (qv a y)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (hf y y)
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

theorem radNormal_fixed_error (hj : j.J x = x)
    (ha : ‖a‖ ≤ 1) (hc : Commute (j.mirror (star a)) (star a)) (r : ℝ) :
    ‖j.J ((star a*a) x)-(star a*a) x‖ ≤ 2 * ‖radFreq j r x a‖ := by
  let b := j.mirror (star a)
  have h₁ : j.J ((star a*a) x) = b (j.J (a x)) := by
    unfold b
    rw [j.apply,j.invol,mul_apply_eq_comp]
  have h₂ : b (star a x) = star a (j.J (star a x)) := by
    unfold b
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,j.apply,hj]
  have hs (T : H →L[ℂ] H) (y : H) : T (r • y) = r • T y := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  have he : j.J ((star a*a) x)-(star a*a) x =
      b (j.J (radFreq j r x a)) - star a (radFreq j r x a) := by
    rw [h₁,mul_apply_eq_comp,radFreq,map_sub,map_smul,j.invol,map_sub,map_sub,hs,hs,h₂]
    abel
  rw [he,two_mul]
  apply (norm_sub_le _ _).trans
  have hb : ‖b‖ ≤ 1 := by unfold b; rwa [j.mirror_norm,norm_star]
  refine add_le_add (((b.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)).trans ?_)
    (((star a).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (by rwa [norm_star])))
  exact (j.norm _).le

theorem RadWOT.fixed {α : Type*} {l : Filter α} [l.NeBot] {f : α → H →L[ℂ] H}
    (h : RadWOT l f a)
    (he : Tendsto (fun n => ‖j.J (f n x) - f n x‖) l (𝓝 0)) : j.J (a x) = a x := by
  apply ext_inner_left ℂ
  intro w
  have hw : Tendsto (fun n => ⟪w,j.J (f n x)⟫_ℂ) l (𝓝 ⟪w,j.J (a x)⟫_ℂ) := by
    simp_rw [j.swap' w]
    simpa only [Complex.star_def,inner_conj_symm] using (h x (j.J w)).star
  apply tendsto_nhds_unique _ (h x w)
  apply hw.congr_dist
  simp only [dist_eq_norm,← inner_sub_right]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_inner_le_norm _ _)
    (by simpa only [mul_zero] using he.const_mul ‖w‖)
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

structure RadCentral (B : StarSubalgebra ℂ (H →L[ℂ] H)) (a : H →L[ℂ] H) : Prop where
  mem : a ∈ B
  self : star a = a
  comm : ∀ b ∈ B, Commute a b

structure RadCentralProj (B : StarSubalgebra ℂ (H →L[ℂ] H)) (a : H →L[ℂ] H)
    : Prop extends RadCentral B a where
  idem : a*a = a

theorem radNormal_ext (hd : OrbitDense (commutantAlgebra R) x)
    (ha : a ∈ R) (hb : b ∈ R) (he : a x = b x) : a = b := by
  apply ContinuousLinearMap.ext
  intro y
  apply DenseRange.induction_on hd (p := fun v => a v = b v) y
    (isClosed_eq a.continuous b.continuous)
  intro c
  change a (c.val x) = b (c.val x)
  rw [← mul_apply_eq_comp a,← (commutant_iff.mp c.property a ha).eq,mul_apply_eq_comp,
    ← mul_apply_eq_comp b,← (commutant_iff.mp c.property b hb).eq,mul_apply_eq_comp,he]

theorem StandardModular.radCentral_of_fixed
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hs : star a = a) (hj : d.j.J (a x) = a x) :
    RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) a := by
  refine ⟨ha,hs,?_⟩
  intro b hb
  have hm := d.mirror_left _ ha.1
  have he : a x = d.j.mirror a x := by rw [d.j.apply,d.fixed,hj]
  have he' : star a x = star (d.j.mirror a) x := by rw [d.j.star_mirror,hs,he]
  have hw := (stableAlgebra_vec d.codense hb).opposite_exact hx ha.1 hm he he'
  apply radNormal_ext d.codense
    ((StarSubalgebra.centralizer ℂ S).mul_mem ha.1 hb.1)
    ((StarSubalgebra.centralizer ℂ S).mul_mem hb.1 ha.1)
  rw [mul_apply_eq_comp,hw,← mul_apply_eq_comp,(commutant_iff.mp hm b hb.1).eq,
    mul_apply_eq_comp,← he,mul_apply_eq_comp]

theorem StandardModular.radCentral_fixed
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) a) :
    d.j.J (a x) = a x := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have hz := (d.center_sa_iff hx ha.mem ha.self).mpr ha.comm
  have hf : d.F (d.F (a x)) = a x := by
    rw [← mul_apply_eq_comp,d.pair.defect,sub_apply,mul_apply_eq_comp,hz,
      map_zero,sub_zero,one_apply_eq_self]
  have hp : 0 ≤ d.F := by rw [d.root]; exact CFC.sqrt_nonneg _
  have hv (v : H) : 0 ≤ qv d.F v := by
    have h := qv_squares (CFC.sqrt d.F) v
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp] at h
  have hF : d.F (a x) = a x := by
    have h := hv (d.F (a x)-a x)
    have e : d.F (d.F (a x)-a x) = -(d.F (a x)-a x) := by rw [map_sub,hf,neg_sub]
    rw [qv,e,inner_neg_right,map_neg,inner_self_eq_norm_sq] at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  have h := d.jf (a x)
  rw [hF,planeDiff_eq,saProject_fixed x ha.mem.1 ha.self] at h
  rw [saDefect_eq,saProject_fixed x ha.mem.1 ha.self,add_sub_cancel_left] at hz
  rwa [hz,sub_zero] at h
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

theorem radNormal_freq_star (hr : 0 < r)
    (hf : Tendsto (fun n => ‖radFreq j r x (v n)‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖radFreq j r⁻¹ x (star (v n))‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n => r⁻¹*‖radFreq j r x (v n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hf.const_mul r⁻¹
  apply h.congr'
  filter_upwards with n
  have he := congrArg norm (radFreq_swap j x hr (v n))
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_neg,j.norm] at he
  rw [← he,inv_mul_cancel_left₀ hr.ne']

theorem StandardModular.radNormal_column_limit
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hv : ∀ n, v n ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hn : ∀ n, ‖v n‖ ≤ 1)
    (hf : Tendsto (fun n => ‖radFreq d.j r x (v n)‖) atTop (𝓝 0)) :
    ∃ k, RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) k ∧
      ‖k‖ ≤ 1 ∧ RadWOT alongNat (fun n => star (v n) * v n) k := by
  let R := StarSubalgebra.centralizer ℂ S
  let B := stableAlgebra R x
  let f (n : ℕ) := star (v n)*v n
  have hb (n : ℕ) : ‖f n‖ ≤ 1 := by
    rw [show f n = _ from rfl,CStarRing.norm_star_mul_self]
    exact mul_le_one₀ (hn n) (norm_nonneg _) (hn n)
  obtain ⟨k,hk,hl⟩ := contraction_wot hb
  have h : RadWOT alongNat f k := fun y z => hl z y
  have hmem : ∀ n, f n ∈ B := fun n =>
    B.mul_mem (show star (v n) ∈ B from star_mem (hv n)) (hv n)
  have hB : k ∈ B := by
    rw [show B = _ from stableAlgebra_centralizer S x] at hmem ⊢
    exact wot_centralizer hmem hl
  have hsa : star k = k := h.self (fun n => by simp [f,star_mul])
  refine ⟨k,d.radCentral_of_fixed hx hB hsa ?_,hk,h⟩
  apply h.fixed
  have hu : Tendsto (fun n => 2*‖radFreq d.j r x (v n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hf.const_mul 2
  apply Tendsto.mono_left _ (show alongNat ≤ atTop from Ultrafilter.of_le _)
  apply squeeze_zero (fun n => norm_nonneg _) _ hu
  intro n
  have ha : star (v n) ∈ R := star_mem (hv n).1
  exact radNormal_fixed_error d.fixed (hn n) (commutant_iff.mp (d.mirror_left _ ha) _ ha) r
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

theorem radNormal_inner_diff (c : H →L[ℂ] H) (x y : H) :
    dist ⟪c x,x⟫_ℂ ⟪c y,y⟫_ℂ ≤ ‖c‖ * (‖x‖+‖y‖) * ‖x-y‖ := by
  apply (dist_triangle _ ⟪c y,x⟫_ℂ _).trans
  rw [dist_eq_norm,dist_eq_norm,← inner_sub_left,← inner_sub_right,← map_sub]
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  linarith only [mul_le_mul_of_nonneg_right (c.le_opNorm (x-y)) (norm_nonneg x),
    mul_le_mul_of_nonneg_right (c.le_opNorm y) (norm_nonneg (x-y))]

theorem radNormal_flip (hj : j.J x = x) (ha : j.J (a x) = a x) (hs : star a = a)
    (hc : Commute a b) (hc' : Commute a (star b))
    (hm : Commute (j.mirror (star b)) a) (r : ℝ) :
    ⟪a x,(star b*b) x⟫_ℂ = ⟪a (b x),b x⟫_ℂ ∧
    ⟪a x,((r^2) • (b*star b)) x⟫_ℂ =
      ⟪a (r • j.J (star b x)),r • j.J (star b x)⟫_ℂ := by
  have h : a (j.J (star b x)) = j.J (a (star b x)) := by
    calc
      _ = a (j.mirror (star b) x) := by rw [j.apply,hj]
      _ = j.mirror (star b) (a x) := DFunLike.congr_fun hm.eq.symm x
      _ = _ := by rw [j.apply,ha,← mul_apply_eq_comp,← hc'.eq,mul_apply_eq_comp]
  constructor
  · rw [mul_apply_eq_comp,← adj_pair,← mul_apply_eq_comp b a,← hc.eq,
      mul_apply_eq_comp]
  · have h₁ : ⟪a x,(b*star b) x⟫_ℂ = ⟪star b x,a (star b x)⟫_ℂ := by
      rw [mul_apply_eq_comp,adj_pair,hs,← mul_apply_eq_comp a b,hc.eq,
        mul_apply_eq_comp,← show ⟪star b x,a (star b x)⟫_ℂ =
          ⟪x,b (a (star b x))⟫_ℂ by rw [adj_pair,star_star]]
    rw [smul_apply,← Complex.coe_smul,inner_smul_right,h₁,← Complex.coe_smul r,
      map_smul,h,inner_smul_left,inner_smul_right,Complex.conj_ofReal,j.swap,j.invol,
      Complex.ofReal_pow,sq,mul_assoc]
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

theorem RadCentral.smul_real (ha : RadCentral R a) (t : ℝ) : RadCentral R (t • a) :=
  ⟨by rw [← Complex.coe_smul]; exact R.smul_mem ha.mem _,
   by rw [star_smul,star_trivial,ha.self],fun b hb => (ha.comm _ hb).smul_left t⟩

theorem RadCentral.sub (ha : RadCentral R a) (hb : RadCentral R b) : RadCentral R (a-b) :=
  ⟨R.sub_mem ha.mem hb.mem,by rw [star_sub,ha.self,hb.self],
   fun c hc => (ha.comm _ hc).sub_left (hb.comm _ hc)⟩

theorem RadWOT.smul_real {α : Type*} {l : Filter α}
    {f : α → H →L[ℂ] H} (h : RadWOT l f a) (t : ℝ) :
    RadWOT l (fun n => t • f n) (t • a) := by
  intro y z
  simp only [← Complex.coe_smul,smul_apply,inner_smul_right]
  exact (h y z).const_mul _

set_option maxHeartbeats 480000 in
theorem StandardModular.radNormal_compare
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (hr : 0 < r)
    (hv : ∀ n, v n ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hn : ∀ n, ‖v n‖ ≤ 1)
    (hf : Tendsto (fun n => ‖radFreq d.j r x (v n)‖) atTop (𝓝 0))
    (hk : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) k)
    (hb : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) b)
    (hc : RadWOT alongNat (fun n => star (v n)*v n) k)
    (hw : RadWOT alongNat (fun n => v n*star (v n)) b) :
    b = (r^2)⁻¹ • k := by
  let a := k-r^2 • b
  have ha := hk.sub (hb.smul_real (r^2))
  have hj : d.j.J (a x) = a x := d.radCentral_fixed hx ha
  have he : ⟪a x,k x⟫_ℂ = ⟪a x,(r^2 • b) x⟫_ℂ := by
    apply tendsto_nhds_unique _ (hw.smul_real (r^2) x (a x))
    apply (hc x (a x)).congr_dist
    have hu : Tendsto (fun n => ‖a‖*(1+r)*‖radFreq d.j r x (v n)‖) alongNat (𝓝 0) := by
      apply Tendsto.mono_left _ (show alongNat ≤ atTop from Ultrafilter.of_le _)
      simpa only [mul_zero] using hf.const_mul (‖a‖*(1+r))
    apply squeeze_zero (fun _ => dist_nonneg) _ hu
    intro n
    let u := v n
    have hs : star u ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x := star_mem (hv n)
    obtain ⟨h₁,h₂⟩ := radNormal_flip d.fixed hj ha.self (ha.comm _ (hv n)) (ha.comm _ hs)
      (commutant_iff.mp (d.mirror_left _ hs.1) _ ha.mem.1) r
    dsimp only
    rw [h₁,h₂]
    have h₃ : ‖v n x‖ ≤ 1 := ((v n).le_opNorm x).trans (by rw [hx,mul_one]; exact hn n)
    have h₄ : ‖r • d.j.J (star (v n) x)‖ ≤ r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,d.j.norm]
      apply mul_le_of_le_one_right hr.le
      exact ((star (v n)).le_opNorm x).trans (by rw [hx,mul_one,norm_star]; exact hn n)
    apply (radNormal_inner_diff _ _ _).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (norm_nonneg _)) (norm_nonneg _)
  have hz : ⟪a x,a x⟫_ℂ = 0 := by
    change ⟪a x,k x-(r^2 • b) x⟫_ℂ = 0
    rw [inner_sub_right,he,sub_self]
  have heq := radNormal_ext d.codense hk.mem.1 (hb.smul_real (r^2)).mem.1
    (sub_eq_zero.mp (show k x - (r^2 • b) x = 0 from inner_self_eq_zero.mp hz))
  rw [heq,inv_smul_smul₀ (by positivity : r^2 ≠ 0)]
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

theorem StandardModular.radNormal_prelimit
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hr : 0 < r) {z : H →L[ℂ] H} {m : ℝ}
    (hz : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) z)
    (hv : ∀ n, v n ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : ∀ n, z * v n = v n)
    (hn : ∀ n, ‖v n‖ ≤ 1)
    (hm : ∀ n, m*‖z x‖^2 ≤ ‖v n x‖^2)
    (hf : Tendsto (fun n => ‖radFreq d.j r x (v n)‖) atTop (𝓝 0)) :
    ∃ k, RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) k ∧
      ‖k‖ ≤ 1 ∧ z*k = k ∧ m*‖z x‖^2 ≤ qv k x ∧
      RadWOT alongNat (fun n => star (v n)*v n) k ∧
      RadWOT alongNat (fun n => v n*star (v n)) ((r^2)⁻¹ • k) := by
  obtain ⟨k,hk,hk',hc⟩ := d.radNormal_column_limit hx hv hn hf
  obtain ⟨b,hb,_,hw⟩ := d.radNormal_column_limit hx (v := fun n => star (v n))
    (fun n => star_mem (hv n)) (fun n => by rw [norm_star]; exact hn n)
    (radNormal_freq_star hr hf)
  have hw' : RadWOT alongNat (fun n => v n*star (v n)) b :=
    hw.congr (fun n => by rw [star_star])
  have h := d.radNormal_compare hx hr hv hn hf hk hb hc hw'
  refine ⟨k,hk,hk',?_,?_,hc,h ▸ hw'⟩
  · apply RadWOT.unique _ hc
    apply (hc.mul_left z).congr
    intro n
    rw [← mul_assoc,(hz.comm (star (v n)) (star_mem (hv n))).eq,mul_assoc,he]
  · apply ge_of_tendsto (hc.qv_limit x)
    filter_upwards with n
    rw [show qv (star (v n)*v n) x = ‖v n x‖^2 by
      rw [← qv_one,← qv_pull,mul_one]]
    exact hm n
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

theorem radNormal_inverse (ha : IsSelfAdjoint a)
    (hn : ∀ u ∈ spectrum ℝ a, 0 ≤ u) {t : ℝ} (ht : 0 < t) :
    ∃ f : ℝ → ℝ, cfc f a * cfc f a * (a+t • 1) = 1 := by
  let f : ℝ → ℝ := fun u => (Real.sqrt (u+t))⁻¹
  let g : ℝ → ℝ := fun u => u+t
  have hg : ContinuousOn g (spectrum ℝ a) := by unfold g; fun_prop
  have hf : ContinuousOn f (spectrum ℝ a) :=
    (Real.continuous_sqrt.comp_continuousOn hg).inv₀
      (fun u hu => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hn u hu) ht)).ne')
  have he : cfc g a = a+t • 1 := by
    dsimp only [g]
    rw [cfc_add a (fun x : ℝ => x) (fun _ => t),cfc_id' ℝ a ha,
      cfc_const t a ha,Algebra.algebraMap_eq_smul_one]
  have hd : EqOn (fun u => f u*f u*g u) 1 (spectrum ℝ a) := by
    intro u hu
    dsimp only [f,g,Pi.one_apply]
    rw [← mul_inv,Real.mul_self_sqrt (add_nonneg (hn u hu) ht.le),
      inv_mul_cancel₀ (add_pos_of_nonneg_of_pos (hn u hu) ht).ne']
  refine ⟨f,?_⟩
  rw [← he,← cfc_mul f f a hf hf,← cfc_mul (fun x => f x*f x) g a (hf.mul hf) hg,
    cfc_congr hd,cfc_one ℝ a ha]

theorem RadCentral.cfc_real (ha : RadCentral (StarSubalgebra.centralizer ℂ S) a)
    (f : ℝ → ℝ) : RadCentral (StarSubalgebra.centralizer ℂ S) (cfc f a) := by
  refine ⟨?_,(cfc_predicate f a).star_eq,fun b hb => (ha.comm b hb).cfc_real f⟩
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro b hb
  obtain ⟨h₁,h₂⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).mp ha.mem b hb
  exact ⟨((show Commute a b from h₁.symm).cfc_real f).eq.symm,
    ((show Commute a (star b) from h₂.symm).cfc_real f).eq.symm⟩

theorem RadCentral.mul (ha : RadCentral R a) (hb : RadCentral R b) : RadCentral R (a*b) :=
  ⟨R.mul_mem ha.mem hb.mem,by rw [star_mul,ha.self,hb.self,(hb.comm _ ha.mem).eq],
    fun c hc => (ha.comm _ hc).mul_left (hb.comm _ hc)⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X p : H →L[ℂ] H} {t : ℝ}

theorem radNormal_positive_slice (hX : star X = X) (t : ℝ) : ∃ p, RadSlice X t p ∧ ∀ u ∈ spectrum ℝ (p*(X-t • 1)), 0 ≤ u := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let S := X - t • 1
  have hs : IsSelfAdjoint S := by
    unfold S IsSelfAdjoint
    rw [star_sub,hX,star_smul,star_trivial,star_one]
  obtain ⟨p,hp,hi,hpos,hneg,hc⟩ := support_for_sign S
  have he : p*S = S⁺ := by
    calc
      _ = p*(S⁺-S⁻) := by rw [CFC.posPart_sub_negPart S hs]
      _ = S⁺ := by rw [mul_sub,hpos,hneg,sub_zero]
  have hq (T : H →L[ℂ] H) (h : 0 ≤ T) (z : H) : 0 ≤ qv T z := by
    have h' := qv_squares (CFC.sqrt T) z
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ h] at h'
  have hf (a) (ha : Commute X a) : Commute S a :=
    ha.sub_left ((Commute.one_left _).smul_left t)
  have hb (u : ℝ) (hu : u ∈ spectrum ℝ (p*S)) : 0 ≤ u := by
    rw [he] at hu
    exact spectrum_nonneg_of_nonneg (CFC.posPart_nonneg S) hu
  refine ⟨p,⟨hp,hi,fun a h h' => hc a (hf _ h) (hf _ h'),?_,?_⟩,hb⟩
  · intro z hz
    have h := hq _ (CFC.posPart_nonneg S) z
    rw [← he] at h
    have he' : qv (p*S) z = qv S z := by
      unfold qv
      rw [mul_apply_eq_comp,← show ⟪p z,S z⟫_ℂ = ⟪z,p (S z)⟫_ℂ by rw [adj_pair,hp],hz]
    rw [he',show S = X-t • 1 from rfl,qv_sub,qv_smul,qv_one] at h
    exact sub_nonneg.mp h
  · intro z hz
    have h := hq _ (CFC.negPart_nonneg S) z
    have he' : p*S - S = S⁻ := by rw [he,sub_eq_iff_eq_add,add_comm,
      ← sub_eq_iff_eq_add,CFC.posPart_sub_negPart S hs]
    have hv : qv (p*S) z = 0 := by
      unfold qv
      rw [mul_apply_eq_comp,← show ⟪p z,S z⟫_ℂ = ⟪z,p (S z)⟫_ℂ by rw [adj_pair,hp],hz,
        inner_zero_left,map_zero]
    rw [← he',qv_sub,hv,show S = X-t • 1 from rfl,qv_sub,qv_smul,qv_one] at h
    linarith only [h]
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

theorem radNormal_correction (hk : RadCentral (StarSubalgebra.centralizer ℂ S) k)
    {t : ℝ} (ht : 0 < t) :
    let B := StarSubalgebra.centralizer ℂ S
    ∃ p, RadCentralProj B p ∧ RadSlice k t p ∧
      ∃ w, RadCentral B w ∧ p*w = w ∧ w*w*k = p ∧ ‖w‖ ≤ Real.sqrt t⁻¹ := by
  intro B
  obtain ⟨p,hp,hpos⟩ := radNormal_positive_slice hk.self t
  have hpr : p ∈ B := hp.mem hk.mem
  have hc : RadCentral B p :=
    ⟨hpr,hp.self,fun a ha => hp.comm _ (hk.comm a ha) (hk.comm _ (star_mem ha))⟩
  have hone : RadCentral B (1 : H →L[ℂ] H) :=
    ⟨B.one_mem,star_one _,fun _ _ => Commute.one_left _⟩
  let D := p*(k-t • 1)
  have hD : RadCentral B D := hc.mul (hk.sub (hone.smul_real t))
  obtain ⟨f,hf⟩ := radNormal_inverse (show IsSelfAdjoint D from hD.self) hpos ht
  let F := cfc f D
  have hF : RadCentral B F := hD.cfc_real f
  have hFp : p*F = F*p := (hc.comm _ hF.mem).eq
  have hDp : D*p = D := by
    rw [(hD.comm _ hpr).eq]
    change p*(p*(k-t • 1)) = p*(k-t • 1)
    rw [← mul_assoc,hp.idem]
  have hdk : (D+t • 1)*p = p*k := by
    rw [add_mul,hDp,smul_mul_assoc,one_mul]
    unfold D
    rw [mul_sub,mul_smul_comm,mul_one,sub_add_cancel]
  let w := F*p
  have hw : RadCentral B w := hF.mul hc
  have hpw : p*w = w := by unfold w; rw [← mul_assoc,hFp,mul_assoc,hp.idem]
  have hww : w*w*k = p := by
    unfold w
    rw [← mul_assoc (F*p) F p,mul_assoc F p F,hFp,← mul_assoc F F p,
      mul_assoc (F*F) p p,hp.idem,mul_assoc (F*F),← hdk,← mul_assoc (F*F)]
    change (cfc f D * cfc f D * (D + t • 1))*p = p
    rw [hf,one_mul]
  refine ⟨p,⟨hc,hp.idem⟩,hp,w,hw,hpw,hww,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hq := hp.high (w v) (by rw [← mul_apply_eq_comp,hpw])
  rw [← qv_pull,hw.self,mul_assoc,← (hw.comm k hk.mem).eq,← mul_assoc,hww,
    qv_proj hp.self hp.idem] at hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),le_inv_mul_iff₀ ht] 
  exact hq.trans (pow_le_pow_left₀ (norm_nonneg _) (hp.contract _) 2)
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {z : H →L[ℂ] H}

theorem RadCentralProj.diff (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (hle : e*p=p) : RadCentralProj B (e-p) := by
  refine ⟨he.toRadCentral.sub hp.toRadCentral,?_⟩
  rw [sub_mul,mul_sub,mul_sub,he.idem,hp.idem,(hp.comm e he.mem).eq,hle,sub_self,sub_zero]

theorem RadCentralProj.plus (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (ho : e*p=0) : RadCentralProj B (e+p) := by
  refine ⟨⟨B.add_mem he.mem hp.mem,by rw [star_add,he.self,hp.self],
    fun _ hc => (he.comm _ hc).add_left (hp.comm _ hc)⟩,?_⟩
  rw [add_mul,mul_add,mul_add,he.idem,hp.idem,(hp.comm e he.mem).eq,ho,add_zero,zero_add]

theorem RadCentralProj.weights (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (hle : e*p=p) (x : H) : ‖(e-p) x‖^2 = ‖e x‖^2 - ‖p x‖^2 := by
  have hd := he.diff hp hle
  rw [← qv_proj hd.self hd.idem,qv_sub,qv_proj he.self he.idem,qv_proj hp.self hp.idem]

theorem RadCentralProj.norm_point (he : RadCentralProj B e) (x : H) : ‖e x‖ ≤ ‖x‖ :=
  (e.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (projection_contracts he.self he.idem))

theorem RadCentralProj.restrict_mass (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (hk : RadCentral B k) (hsub : e*k=k) {t : ℝ} (ht : 0 < t)
    (hs : RadSlice k t p) : e*p=p := by
  apply ContinuousLinearMap.ext
  intro y
  let v := p y - e (p y)
  have hv : p v = v := by
    unfold v
    rw [map_sub,← mul_apply_eq_comp p e,(hp.comm _ he.mem).eq,mul_apply_eq_comp,
      ← mul_apply_eq_comp p p,hp.idem]
  have hev : k v = 0 := by
    unfold v
    rw [map_sub,← mul_apply_eq_comp k e,(hk.comm _ he.mem).eq,hsub,sub_self]
  have h := hs.high v hv
  rw [qv,hev,inner_zero_right,map_zero] at h
  have hh : ‖v‖^2 ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using h) ht
  have hz : ‖v‖ = 0 := by nlinarith only [hh,norm_nonneg v]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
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

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {t m : ℝ}

theorem RadCentralProj.pull (hp : RadCentralProj B p) (hk : RadCentral B k) (x : H) :
    qv k (p x) = qv (k*p) x := by
  rw [← qv_pull,hp.self,(hp.comm _ hk.mem).eq,mul_assoc,hp.idem]

theorem RadCentralProj.lower_mass (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (hk : RadCentral B k) (hsub : e*k=k) (hkp : e*p=p)
    (hn : ‖k‖ ≤ 1) (h : m*‖e x‖^2 ≤ qv k x)
    (hs : RadSlice k t p) (ht : 0 < t) (hm : t ≤ m/2) :
    t * ‖e x‖^2 ≤ ‖p x‖^2 := by
  have hl : qv k ((e-p) x) ≤ t*‖(e-p) x‖^2 :=
    hs.low _ (by rw [← mul_apply_eq_comp,mul_sub,(hp.comm _ he.mem).eq,hkp,hp.idem,
      sub_self,zero_apply])
  rw [(he.diff hp hkp).pull hk,mul_sub,(hk.comm _ he.mem).eq,hsub,qv_sub,
    he.weights hp hkp x] at hl
  have hh : qv (k*p) x ≤ ‖p x‖^2 := by
    rw [← hp.pull hk]
    exact (le_abs_self _).trans ((qv_abs _ _).trans
      (mul_le_of_le_one_left (sq_nonneg _) hn))
  linarith only [hl,hh,h,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖e x‖),
    mul_nonneg ht.le (sq_nonneg ‖p x‖)]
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

structure RadPrepared (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H)
    (x : H) (e : H →L[ℂ] H) (r K : ℝ) (v : ℕ → H →L[ℂ] H) : Prop where
  mem : ∀ n, v n ∈ B
  support : ∀ n, e*v n = v n
  bound : ∀ n, ‖v n‖ ≤ K
  freq : Tendsto (fun n => ‖radFreq j r x (v n)‖) atTop (𝓝 0)
  col : RadWOT alongNat (fun n => star (v n)*v n) e
  row : RadWOT alongNat (fun n => v n*star (v n)) ((r^2)⁻¹ • e)

theorem radNormal_adjust_freq (hj : j.J x = x)
    (hw : j.J (w x) = w x) (hs : star w = w)
    (hc : Commute (j.mirror (star a)) w) (r : ℝ) :
    radFreq j r x (w*a) = w (radFreq j r x a) := by
  have he : j.J (star a (w x)) = w (j.J (star a x)) := by
    calc
      _ = j.mirror (star a) (w x) := by rw [j.apply,hw]
      _ = w (j.mirror (star a) x) := DFunLike.congr_fun hc.eq x
      _ = _ := by rw [j.apply,hj]
  rw [radFreq,radFreq,mul_apply_eq_comp,star_mul,hs,mul_apply_eq_comp,he,map_sub,
    ← Complex.coe_smul,← Complex.coe_smul,map_smul]

theorem StandardModular.radNormal_adjust
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hv : ∀ n, v n ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hn : ∀ n, ‖v n‖ ≤ 1)
    (hf : Tendsto (fun n => ‖radFreq d.j r x (v n)‖) atTop (𝓝 0))
    (hc : RadWOT alongNat (fun n => star (v n)*v n) k)
    (hr : RadWOT alongNat (fun n => v n*star (v n)) ((r^2)⁻¹ • k))
    (hw : RadCentral (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) w)
    (hpw : p*w = w) (he : w*w*k = p) (hb : ‖w‖ ≤ K) :
    RadPrepared (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x p r K
      (fun n => w*v n) := by
  let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
  refine ⟨fun n => B.mul_mem hw.mem (hv n),fun n => by rw [← mul_assoc,hpw],
    fun n => (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn n)).trans hb),
    ?_,?_,?_⟩
  · have hm : Tendsto (fun n => ‖w‖*‖radFreq d.j r x (v n)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hf.const_mul ‖w‖
    apply squeeze_zero (fun _ => norm_nonneg _) _ hm
    intro n
    have ha : star (v n) ∈ B := star_mem (hv n)
    rw [radNormal_adjust_freq d.fixed (d.radCentral_fixed hx hw) hw.self
      (commutant_iff.mp (d.mirror_left _ ha.1) _ hw.mem.1)]
    exact w.le_opNorm _
  · rw [← he]
    apply (hc.mul_left (w*w)).congr
    intro n
    have hs : Commute (w*w) (star (v n)) :=
      (hw.mul hw).comm _ (star_mem (hv n))
    rw [star_mul,hw.self,← mul_assoc (w*w),hs.eq,mul_assoc,mul_assoc,mul_assoc]
  · have h : w*w*((r^2)⁻¹ • k) = (r^2)⁻¹ • p := by rw [mul_smul_comm,he]
    rw [← h]
    apply (hr.mul_left (w*w)).congr
    intro n
    have hs := hw.comm _ (B.mul_mem (hv n)
      (show star (v n) ∈ B from star_mem (hv n)))
    rw [star_mul,hw.self,mul_assoc w w,hs.eq]
    simp only [mul_assoc]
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

def RadSupply (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H)
    (x : H) (e : H →L[ℂ] H) (r m : ℝ) : Prop :=
  ∀ z, RadCentralProj B z → e*z = z → z ≠ 0 →
    ∃ v : ℕ → H →L[ℂ] H, (∀ n, v n ∈ B) ∧ (∀ n, z*v n = v n) ∧
      (∀ n, ‖v n‖ ≤ 1) ∧ (∀ n, m*‖z x‖^2 ≤ ‖v n x‖^2) ∧
      Tendsto (fun n => ‖v n x - r • j.J (star (v n) x)‖) atTop (𝓝 0)

theorem StandardModular.radNormal_extract
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hr : 0 < r) (ht : 0 < t) (htm : t ≤ m/2)
    (hs : RadSupply (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r m)
    (hz : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) z)
    (he : e*z=z) (hn : z ≠ 0) :
    let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
    ∃ p, RadCentralProj B p ∧ z*p=p ∧ t*‖z x‖^2 ≤ ‖p x‖^2 ∧
      ∃ u, RadPrepared B d.j x p r (Real.sqrt t⁻¹) u := by
  intro B
  obtain ⟨v,hv,hev,h₁,h₂,hf⟩ := hs z hz he hn
  obtain ⟨k,hk,hk',h₃,h₄,hc,hw⟩ := d.radNormal_prelimit hx hr hz hv hev h₁ h₂ hf
  have h : ∃ p, RadCentralProj B p ∧ RadSlice k t p ∧
      ∃ w, RadCentral B w ∧ p*w=w ∧ w*w*k=p ∧ ‖w‖ ≤ Real.sqrt t⁻¹ := by
    have hB : B = StarSubalgebra.centralizer ℂ (insert
        (stableProjection (StarSubalgebra.centralizer ℂ S) x) S) := stableAlgebra_centralizer S x
    change RadCentral B k at hk
    rw [hB] at hk ⊢
    exact radNormal_correction hk ht
  obtain ⟨p,hp,hsp,w,hw',hpw,hww,hb⟩ := h
  have hzp := hz.restrict_mass hp hk h₃ ht hsp
  exact ⟨p,hp,hzp,hz.lower_mass hp hk h₃ hzp hk' h₄ hsp ht htm,_,
    d.radNormal_adjust hx hv h₁ hf hc hw hw' hpw hww hb⟩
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

theorem radNormal_cross (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (ho : e*p=0) (ha : a ∈ B) (hb : b ∈ B) (hea : e*a=a) (hpb : p*b=b) :
    star a*b=0 ∧ a*star b=0 := by
  have aux (A D : H →L[ℂ] H) (hA : A ∈ B)
      (hEA : e*A=A) (hPD : p*D=D) : A*D=0 := by
    have hAe : A*e=A := (he.comm _ hA).eq.symm.trans hEA
    calc
      _ = A*e*(p*D) := by rw [hAe,hPD]
      _ = 0 := by rw [← mul_assoc,mul_assoc A e p,ho,mul_zero,zero_mul]
  have hsa : e*star a=star a := by
    rw [(he.comm _ (show star a ∈ B from star_mem ha)).eq,← he.self,← star_mul,hea]
  have hsb : p*star b=star b := by
    rw [(hp.comm _ (show star b ∈ B from star_mem hb)).eq,← hp.self,← star_mul,hpb]
  exact ⟨aux _ _ (star_mem ha) hsa hpb,aux _ _ ha hea hsb⟩

theorem radNormal_sum_norm (he : RadCentralProj B e) (hp : RadCentralProj B p)
    (ho : e*p=0) (ha : a ∈ B) (hb : b ∈ B) (hea : e*a=a) (hpb : p*b=b)
    (hna : ‖a‖ ≤ K) (hnb : ‖b‖ ≤ K) : ‖a+b‖ ≤ K := by
  have hK := (norm_nonneg _).trans hna
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro u
  have hor : ⟪a u,b u⟫_ℂ = 0 := by
    rw [adj_pair,← mul_apply_eq_comp,(radNormal_cross he hp ho ha hb hea hpb).1,
      zero_apply,inner_zero_right]
  have ha' : ‖a u‖ ≤ K*‖e u‖ := by
    have h := (a.le_opNorm (e u)).trans (mul_le_mul_of_nonneg_right hna (norm_nonneg _))
    rwa [← mul_apply_eq_comp,← (he.comm a ha).eq,hea] at h
  have hb' : ‖b u‖ ≤ K*‖p u‖ := by
    have h := (b.le_opNorm (p u)).trans (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
    rwa [← mul_apply_eq_comp,← (hp.comm b hb).eq,hpb] at h
  have h₁ := he.plus hp ho
  have h₂ : ‖e u‖^2+‖p u‖^2 ≤ ‖u‖^2 := by
    have h₃ := h₁.weights hp (by rw [add_mul,ho,hp.idem,zero_add]) u
    rw [add_sub_cancel_right] at h₃
    linarith only [h₃,pow_le_pow_left₀ (norm_nonneg _) (h₁.norm_point u) 2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_apply,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hor]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ha' 2,
    pow_le_pow_left₀ (norm_nonneg _) hb' 2,mul_le_mul_of_nonneg_left h₂ (sq_nonneg K)]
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

theorem radPrepared_zero (B : StarSubalgebra ℂ (H →L[ℂ] H))
    (j : ModConj H) (x : H) (r : ℝ) (hK : 0 ≤ K) :
    RadCentralProj B 0 ∧ RadPrepared B j x 0 r K (fun _ => 0) := by
  refine ⟨⟨⟨B.zero_mem,star_zero _,fun _ _ => Commute.zero_left _⟩,zero_mul _⟩,
    fun _ => B.zero_mem,fun _ => zero_mul _,fun _ => by simpa using hK,?_,?_,?_⟩
  · simp only [radFreq,star_zero,zero_apply,map_zero,smul_zero,sub_zero,norm_zero]
    exact tendsto_const_nhds
  · intro y z
    simp [tendsto_const_nhds]
  · intro y z
    simp [tendsto_const_nhds]

theorem RadPrepared.sum {u : ℕ → H →L[ℂ] H}
    (hv : RadPrepared B j x e r K v) (hu : RadPrepared B j x p r K u)
    (he : RadCentralProj B e) (hp : RadCentralProj B p) (ho : e*p=0) :
    RadPrepared B j x (e+p) r K (fun n => v n + u n) := by
  have h₁ (n : ℕ) := radNormal_cross he hp ho (hv.mem n) (hu.mem n) (hv.support n) (hu.support n)
  have h₂ (n : ℕ) := radNormal_cross hp he ((hp.comm _ he.mem).eq.trans ho)
    (hu.mem n) (hv.mem n) (hu.support n) (hv.support n)
  refine ⟨fun n => B.add_mem (hv.mem n) (hu.mem n),?_,fun n =>
    radNormal_sum_norm he hp ho (hv.mem n) (hu.mem n) (hv.support n)
      (hu.support n) (hv.bound n) (hu.bound n),?_,?_,?_⟩
  · intro n
    have hev : p*v n = 0 := by
      calc
        _ = p*(e*v n) := by rw [hv.support]
        _ = 0 := by rw [← mul_assoc,(hp.comm _ he.mem).eq,ho,zero_mul]
    have hpu : e*u n = 0 := by
      calc
        _ = e*(p*u n) := by rw [hu.support]
        _ = 0 := by rw [← mul_assoc,ho,zero_mul]
    rw [add_mul,mul_add,mul_add,hv.support,hu.support,hev,hpu,add_zero,zero_add]
  · have hf := hv.freq.add hu.freq
    rw [zero_add] at hf
    apply squeeze_zero (fun _ => norm_nonneg _) _ hf
    intro n
    have hf' : radFreq j r x (v n+u n) = radFreq j r x (v n) + radFreq j r x (u n) := by
      simp only [radFreq,add_apply,star_add,map_add,smul_add]
      abel
    rw [hf']
    exact norm_add_le _ _
  · apply (hv.col.add hu.col).congr
    intro n
    rw [star_add,add_mul,mul_add,mul_add,(h₁ n).1,(h₂ n).1,add_zero,zero_add]
  · rw [smul_add]
    apply (hv.row.add hu.row).congr
    intro n
    rw [star_add,add_mul,mul_add,mul_add,(h₁ n).2,(h₂ n).2,add_zero,zero_add]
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

theorem StandardModular.radNormal_finite
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 1) (htm : t ≤ m/2)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (hs : RadSupply (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r m) (n : ℕ) :
    let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
    ∃ p, RadCentralProj B p ∧ e*p=p ∧ ‖(e-p) x‖^2 ≤ (1-t)^n*‖e x‖^2 ∧
      ∃ v, RadPrepared B d.j x p r (Real.sqrt t⁻¹) v := by
  intro B
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  induction n with
  | zero =>
    obtain ⟨hp,hv⟩ := radPrepared_zero B d.j x r (Real.sqrt_nonneg t⁻¹)
    exact ⟨0,hp,mul_zero _,by rw [sub_zero,pow_zero,one_mul],_,hv⟩
  | succ n ih =>
    obtain ⟨p,hp,hep,hmass,v,hv⟩ := ih
    by_cases hz : e-p=0
    · exact ⟨p,hp,hep,by rw [hz,zero_apply,norm_zero,sq,zero_mul]; positivity,v,hv⟩
    have hsub : e*(e-p) = e-p := by rw [mul_sub,he.idem,hep]
    obtain ⟨q,hq,hq',h₁,u,hu⟩ :=
      d.radNormal_extract hx hr ht htm hs (he.diff hp hep) hsub hz
    have ho : p*q=0 := by
      calc
        _ = p*((e-p)*q) := by rw [hq']
        _ = 0 := by rw [← mul_assoc,mul_sub,(hp.comm _ he.mem).eq,hep,hp.idem,sub_self,zero_mul]
    have heq : e*q=q := by
      calc
        _ = e*((e-p)*q) := by rw [hq']
        _ = q := by rw [← mul_assoc,hsub,hq']
    refine ⟨p+q,hp.plus hq ho,by rw [mul_add,hep,heq],?_,_,hv.sum hu hp hq ho⟩
    rw [← sub_sub,(he.diff hp hep).weights hq hq',pow_succ (1-t) n]
    linarith only [h₁,mul_le_mul_of_nonneg_left hmass h₀]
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

omit [CompleteSpace H] in
theorem radNormal_dense_limit {α : Type*} {D : α → H}
    (hd : DenseRange D) {f : ℕ → H → ℂ} {g : H → ℂ}
    (hc : Continuous g) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n y z, dist (f n y) (f n z) ≤ C * dist y z)
    (hf : ∀ i, Tendsto (fun n => f n (D i)) atTop (𝓝 (g (D i)))) (u : H) :
    Tendsto (fun n => f n u) atTop (𝓝 (g u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u)) (ε/3) h
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (hd u) _ (lt_min hδ (div_pos h hC))
  have h₁ := hg (x := D i) (by rw [dist_comm]; exact (lt_min_iff.mp hi).1)
  have h₂ := (lt_div_iff₀ hC).mp (lt_min_iff.mp hi).2
  filter_upwards [Metric.tendsto_nhds.mp (hf i) (ε/3) h] with n hn
  linarith only [h₁,h₂,hb n u (D i),hn,dist_triangle (f n u) (f n (D i)) (g u),
    dist_triangle (f n (D i)) (g (D i)) (g u)]

theorem radNormal_WOT_of_dense {α : Type*} {D : α → H} (hd : DenseRange D)
    (hc : OrbitDense (commutantAlgebra R) x)
    (hv : ∀ n, v n ∈ R) (ha : a ∈ R)
    {K : ℝ} (hb : ∀ n, ‖v n‖ ≤ K)
    (hf : ∀ i, Tendsto (fun n => ⟪D i,v n x⟫_ℂ) atTop (𝓝 ⟪D i,a x⟫_ℂ)) :
    RadWOT atTop v a := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  have ht (z : H) : Tendsto (fun n => ⟪z,v n x⟫_ℂ) atTop (𝓝 ⟪z,a x⟫_ℂ) := by
    apply radNormal_dense_limit hd (f := fun n w => ⟪w,v n x⟫_ℂ) (g := fun w => ⟪w,a x⟫_ℂ)
      (by fun_prop) (show 0 < K*‖x‖+1 by positivity) _ hf
    intro n y w
    rw [dist_eq_norm,← inner_sub_left,dist_eq_norm y w,mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((v n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _))
  intro y z
  apply radNormal_dense_limit hc (f := fun n w => ⟪z,v n w⟫_ℂ) (g := fun w => ⟪z,a w⟫_ℂ)
    (by fun_prop) (show 0 < ‖z‖*K+1 by positivity)
  · intro n u w
    rw [dist_eq_norm,← inner_sub_right,← map_sub,dist_eq_norm u w]
    apply (norm_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left ((v n).le_opNorm _) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)
  · intro b
    have he (T : H →L[ℂ] H) (hT : T ∈ R) : ⟪z,T (b.val x)⟫_ℂ = ⟪star b.val z,T x⟫_ℂ := by
      rw [adj_pair,star_star,← mul_apply_eq_comp b.val,(commutant_iff.mp b.property _ hT).eq,
        mul_apply_eq_comp]
    change Tendsto (fun n => ⟪z,v n (b.val x)⟫_ℂ) atTop (𝓝 ⟪z,a (b.val x)⟫_ℂ)
    simp_rw [he a ha, show ∀ n, ⟪z,v n (b.val x)⟫_ℂ = ⟪star b.val z,v n x⟫_ℂ from
      fun n => he _ (hv n)]
    exact ht _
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

theorem RadPrepared.select (h : RadPrepared B j x p r K v) (D : ℕ → H)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ i, ‖radFreq j r x (v i)‖ < δ ∧ ∀ k : ℕ, k ≤ n →
      dist ⟪D k,(star (v i)*v i) x⟫_ℂ ⟪D k,p x⟫_ℂ < δ ∧
      dist ⟪D k,(v i*star (v i)) x⟫_ℂ ⟪D k,((r^2)⁻¹ • p) x⟫_ℂ < δ := by
  have hf := h.freq.mono_left (show alongNat ≤ atTop from Ultrafilter.of_le _)
  have h₁ := hf.eventually_lt tendsto_const_nhds hd
  have h₂ : ∀ᶠ i in alongNat, ∀ k ∈ Finset.range (n+1),
      dist ⟪D k,(star (v i)*v i) x⟫_ℂ ⟪D k,p x⟫_ℂ < δ ∧
      dist ⟪D k,(v i*star (v i)) x⟫_ℂ ⟪D k,((r^2)⁻¹ • p) x⟫_ℂ < δ := by
    rw [Finset.eventually_all]
    intro k _
    exact (Metric.tendsto_nhds.mp (h.col x (D k)) δ hd).and
      (Metric.tendsto_nhds.mp (h.row x (D k)) δ hd)
  obtain ⟨i,hi,hk⟩ := (h₁.and h₂).exists
  exact ⟨i,hi,fun k hk' => hk k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))⟩

theorem radNormal_test_limit {p : ℕ → H →L[ℂ] H} {δ : ℕ → ℝ}
    (hp : Tendsto (fun n => p n x) atTop (𝓝 (e x)))
    (hd : Tendsto δ atTop (𝓝 0)) (D : ℕ → H)
    (ha : ∀ n k : ℕ, k ≤ n → dist ⟪D k,v n x⟫_ℂ ⟪D k,p n x⟫_ℂ < δ n)
    (k : ℕ) : Tendsto (fun n => ⟪D k,v n x⟫_ℂ) atTop (𝓝 ⟪D k,e x⟫_ℂ) := by
  apply ((tendsto_const_nhds (x := D k)).inner hp).congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun n => dist_nonneg)
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [dist_comm]
  exact (ha n k hn).le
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

theorem RadPrepared.diagonal
    {P : ℕ → H →L[ℂ] H} {V : ℕ → ℕ → H →L[ℂ] H}
    (hc : OrbitDense (commutantAlgebra R) x)
    (hB : B ≤ R) (he : e ∈ B) (hep : ∀ n, e * P n = P n)
    (hp : Tendsto (fun n => P n x) atTop (𝓝 (e x)))
    (h : ∀ n, RadPrepared B j x (P n) r K (V n)) :
    ∃ v, RadNormal B j x e r K v := by
  let D := denseSeq H
  have hD : DenseRange D := denseRange_denseSeq H
  obtain ⟨δ,_,hd,hδ⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose f hf ht using (fun n => (h n).select D n (hd n))
  let v (n : ℕ) := V n (f n)
  have hv (n : ℕ) : v n ∈ B := (h n).mem _
  have hs (n : ℕ) : e*v n = v n := by
    have he' : P n * v n = v n := (h n).support _
    calc
      _ = e * (P n * v n) := by rw [he']
      _ = v n := by rw [← mul_assoc,hep,he']
  have hn (n : ℕ) : ‖v n‖ ≤ K := (h n).bound _
  have hf' : Tendsto (fun n => ‖radFreq j r x (v n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).le) hδ
  refine ⟨v,hv,hs,hn,hf',?_,?_⟩
  · apply radNormal_WOT_of_dense hD hc
      (fun n => R.mul_mem (show star (v n) ∈ R from star_mem (hB (hv n))) (hB (hv n)))
      (hB he) (K := K^2)
    · intro n
      rw [CStarRing.norm_star_mul_self,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
    · exact radNormal_test_limit hp hδ D (fun n k hk => (ht n k hk).1)
  · have hsm : (r^2)⁻¹ • e ∈ R := by rw [← Complex.coe_smul]; exact R.smul_mem (hB he) _
    have hpt : Tendsto (fun n => ((r^2)⁻¹ • P n) x) atTop (𝓝 (((r^2)⁻¹ • e) x)) :=
      hp.const_smul _
    apply radNormal_WOT_of_dense hD hc
      (fun n => R.mul_mem (hB (hv n)) (show star (v n) ∈ R from star_mem (hB (hv n))))
      hsm (K := K^2)
    · intro n
      apply (norm_mul_le _ _).trans
      rw [norm_star,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
    · exact radNormal_test_limit hpt hδ D (fun n k hk => (ht n k hk).2)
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

def radNormalBound (m : ℝ) := Real.sqrt (min (1/2 : ℝ) (m/2))⁻¹

theorem radNormalBound_pos (hm : 0 < m) : 0 < radNormalBound m := by
  unfold radNormalBound
  positivity

/-- Normalization on an arbitrary central projection. The input frequency
multiplier does not enter the uniform bound on the output sequence. -/
theorem StandardModular.radNormal
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (hr : 0 < r) (hm : 0 < m)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (hs : RadSupply (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r m) :
    ∃ v, RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
      d.j x e r (radNormalBound m) v := by
  let t := min (1/2 : ℝ) (m/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htm : t ≤ m/2 := min_le_right _ _
  choose P hP heP hm' V hV using d.radNormal_finite hx hr ht ht' htm he hs
  apply RadPrepared.diagonal (B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    d.codense (fun _ ha => ha.1) he.mem heP _ hV
  have hu : Tendsto (fun n : ℕ => (1-t)^n*‖e x‖^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht') (by linarith only [ht])).mul_const
        (‖e x‖^2)
  have h := squeeze_zero (fun n => sq_nonneg ‖(e-P n) x‖) hm' hu
  have h' : Tendsto (fun n => ‖(e-P n) x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply (tendsto_const_nhds (x := e x)).congr_dist
  simpa only [dist_eq_norm,sub_apply] using h'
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

theorem RadNormal.right_support (h : RadNormal B j x e r K v)
    (he : RadCentralProj B e) (n : ℕ) : v n * e = v n :=
  (he.comm _ (h.mem n)).eq.symm.trans (h.support n)

theorem RadNormal.star_support (h : RadNormal B j x e r K v)
    (he : RadCentralProj B e) (n : ℕ) : e * star (v n) = star (v n) := by
  simpa only [star_mul,he.self] using congrArg star (h.right_support he n)

/-- The adjoint sequence, rescaled by the original multiplier, is normalized
at the reciprocal multiplier. -/
theorem RadNormal.adjoint (h : RadNormal B j x e r K v)
    (he : RadCentralProj B e) (hr : 0 < r) :
    RadNormal B j x e r⁻¹ (r*K) (fun n => r • star (v n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n
    rw [← Complex.coe_smul]
    exact B.smul_mem (show star (v n) ∈ B from star_mem (h.mem n)) _
  · intro n
    rw [mul_smul_comm,h.star_support he]
  · intro n
    rw [norm_smul,norm_star,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (h.bound n) hr.le
  · change Tendsto (fun n => ‖radFreq j r⁻¹ x (r • star (v n))‖) atTop (𝓝 0)
    have hf : Tendsto (fun n => ‖radFreq j r x (v n)‖) atTop (𝓝 0) := h.freq
    exact hf.congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [radFreq_scale,radFreq_swap _ _ hr,norm_neg,j.norm])
  · have hl := h.row.smul_real (r^2)
    rw [smul_inv_smul₀ (by positivity : r^2 ≠ 0)] at hl
    exact hl.congr fun n => by
      rw [star_smul,show star r = r from star_trivial r,star_star,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  · rw [inv_pow,inv_inv]
    exact (h.col.smul_real (r^2)).congr fun n => by
      rw [star_smul,show star r = r from star_trivial r,star_star,smul_mul_assoc,mul_smul_comm,smul_smul,sq]

theorem RadNormal.column_energy (h : RadNormal B j x e r K v)
    (he : RadCentralProj B e) (y : H) :
    Tendsto (fun n => ‖v n y‖^2) atTop (𝓝 (‖e y‖^2)) := by
  have hh := h.col.qv_limit y
  rw [qv_proj he.self he.idem] at hh
  exact hh.congr' (Eventually.of_forall fun n => by dsimp only; rw [← qv_one,← qv_pull,mul_one])

theorem RadNormal.row_energy (h : RadNormal B j x e r K v)
    (he : RadCentralProj B e) (y : H) :
    Tendsto (fun n => ‖star (v n) y‖^2) atTop (𝓝 ((r^2)⁻¹ * ‖e y‖^2)) := by
  have hh := h.row.qv_limit y
  rw [qv_smul,qv_proj he.self he.idem] at hh
  exact hh.congr' (Eventually.of_forall fun n => by dsimp only; rw [← qv_one,← qv_pull,mul_one,star_star])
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

theorem StandardModular.radNormal_restrict
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (h : RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e r K v)
    (hp : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) p)
    (hpe : p*e = p) :
    RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x p r K
      (fun n => p*v n) := by
  let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
  have h₁ : ‖p‖ ≤ 1 := projection_contracts hp.self hp.idem
  refine ⟨fun n => B.mul_mem hp.mem (h.mem n),fun n => by rw [← mul_assoc,hp.idem],
    fun n => (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans (h.bound n)),?_,?_,?_⟩
  · have hf : Tendsto (fun n => ‖radFreq d.j r x (v n)‖) atTop (𝓝 0) := h.freq
    apply squeeze_zero (fun _ => norm_nonneg _) _ hf
    intro n
    have ha : star (v n) ∈ B := star_mem (h.mem n)
    change ‖radFreq d.j r x (p*v n)‖ ≤ _
    rw [radNormal_adjust_freq d.fixed (d.radCentral_fixed hx hp.toRadCentral) hp.self
      (commutant_iff.mp (d.mirror_left _ ha.1) _ hp.mem.1)]
    exact hp.norm_point _
  · have h₂ := h.col.mul_left p
    rw [hpe] at h₂
    apply h₂.congr
    intro n
    have hs := hp.comm _ (show star (v n) ∈ B from star_mem (h.mem n))
    rw [star_mul,hp.self,← mul_assoc p,hs.eq,← mul_assoc (star (v n)*p) p,
      mul_assoc (star (v n)) p p,hp.idem]
  · have h₂ := h.row.mul_left p
    rw [mul_smul_comm,hpe] at h₂
    apply h₂.congr
    intro n
    have hs := hp.comm _ (B.mul_mem (h.mem n)
      (show star (v n) ∈ B from star_mem (h.mem n)))
    rw [star_mul,hp.self,← mul_assoc (p*v n),mul_assoc p (v n),mul_assoc p]
    rw [← hs.eq,← mul_assoc p p,hp.idem]
end PureSW
end
