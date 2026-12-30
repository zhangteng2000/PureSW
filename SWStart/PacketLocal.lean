import SWStart.BalancedColumns
import SWStart.RadMixLimit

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

theorem rad_pair_defect (ha : a ∈ R) (hb : b ∈ commutantAlgebra R)
    (hu : ‖a x - star b x‖ ≤ δ) (hv : ‖star a x - b x‖ ≤ δ) :
    2*‖saDefect R x (a x)‖ ≤ 3*δ := by
  let D := saDefect R x
  let L := planeDiff (saProject R x)
  have hh : D (a x) + D (a x) = (a x - star b x) + D (a x - star b x) -
      L (star a x - b x) := by
    unfold L D
    rw [map_sub,map_sub,saDefect_left x (show star a ∈ R from star_mem ha),
      saDefect_right x hb,star_star,sub_apply,add_apply,one_apply_eq_self,one_apply_eq_self]
    abel
  have hD := (D.le_opNorm (a x - star b x)).trans
    (mul_le_mul (saDefect_bound R x) hu (norm_nonneg _) zero_le_one)
  have hL := (L.le_opNorm (star a x - b x)).trans
    (mul_le_mul (planeDiff_bound R x) hv (norm_nonneg _) zero_le_one)
  rw [one_mul] at hD hL
  have h := norm_sub_le ((a x - star b x) + D (a x - star b x)) (L (star a x - b x))
  rw [← hh,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  change 2 * ‖D (a x)‖ ≤ 3 * δ
  linarith only [hu,hD,hL,h,norm_add_le (a x - star b x) (D (a x - star b x))]

theorem PlaneData.rad_pair_expand (d : PlaneData R x) (y : H) :
    ‖y‖ ≤ ‖y + d.F y‖ := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have hp : 0 ≤ d.F := by rw [d.root]; exact CFC.sqrt_nonneg _
  have h := qv_squares (CFC.sqrt d.F) y
  rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp,qv] at h
  have hh := norm_add_sq (𝕜 := ℂ) y (d.F y)
  nlinarith only [h,hh,sq_nonneg ‖d.F y‖,norm_nonneg (y + d.F y)]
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

theorem StandardModular.rad_pair_freq (d : StandardModular R x)
    {w : PairOps H} (hw : goodPair R w) :
    ‖radFreq d.j 1 x w.1‖ ≤ 3 * dist (actionPair x w) x := by
  let D := saDefect R x
  have h₁ : ‖w.1 x - star w.2 x‖ ≤ dist (actionPair x w) x := by
    rw [← unitary_preserves_norm hw.2.2.2,map_sub,← mul_apply_eq_comp,
      (commutant_iff.mp hw.2.2.1 _ hw.1).eq,← mul_apply_eq_comp w.2,
      hw.2.2.2.2,one_apply_eq_self,dist_eq_norm]
    exact le_rfl
  have h₂ : ‖star w.1 x - w.2 x‖ ≤ dist (actionPair x w) x := by
    rw [← unitary_preserves_norm hw.2.1,map_sub,← mul_apply_eq_comp,hw.2.1.2,
      one_apply_eq_self,← mul_apply_eq_comp,norm_sub_rev,dist_eq_norm]
    exact le_rfl
  have h₃ := rad_pair_defect hw.1 hw.2.2.1 h₁ h₂
  have h₄ := rad_pair_defect (show star w.1 ∈ R from star_mem hw.1)
    (show star w.2 ∈ commutantAlgebra R from star_mem hw.2.2.1)
    (x := x) (δ := dist (actionPair x w) x) (by rwa [star_star]) (by rwa [star_star])
  have hF : d.F (w.1 x) = d.j.J (star w.1 x) + D (d.j.J (star w.1 x)) := by
    rw [← d.j.invol (d.F (w.1 x)),d.jf,saDefect_left x hw.1,sub_apply,one_apply_eq_self,
      map_sub,d.jd,sub_neg_eq_add]
  have he : radFreq d.j 1 x w.1 + d.F (radFreq d.j 1 x w.1) =
      D (w.1 x) + D (d.j.J (star w.1 x)) := by
    rw [radFreq,one_smul,map_sub,hF,d.fj,
      saDefect_left x (show star w.1 ∈ R from star_mem hw.1),
      star_star,sub_apply,one_apply_eq_self]
    unfold D
    abel
  refine (d.toPlaneData.rad_pair_expand _).trans ?_
  rw [he]
  apply (norm_add_le _ _).trans
  unfold D
  rw [← neg_neg (saDefect R x (d.j.J _)),← d.jd,norm_neg,d.j.norm]
  linarith only [h₃,h₄]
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

omit [DecidableEq ι]

def radPacketCol (f : ι → H →L[ℂ] H) := ∑ i, star (f i) * f i
def radPacketRow (f : ι → H →L[ℂ] H) := ∑ i, f i * star (f i)
def radPacketErr (j : ModConj H) (x : H) (f : ι → H →L[ℂ] H) :=
  ∑ i, ‖radFreq j 1 x (f i)‖^2
def radPacketComm (a : H →L[ℂ] H) (x : H) (f : ι → H →L[ℂ] H) :=
  ∑ i, ‖(f i*a-a*f i) x‖^2

variable {α M : Type*} [Fintype M] {c : M → ℝ}

theorem radPacketCol_mix (f : α → ι → H →L[ℂ] H) (p : M → α)
    (hc : ∀ i, 0 ≤ c i) :
    radPacketCol (radMix f p c) = ∑ i, c i • radPacketCol (f (p i)) := by
  simp only [radPacketCol,Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [radMix,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (hc i),
    Complex.coe_smul,star_trivial]

theorem radPacketRow_mix (f : α → ι → H →L[ℂ] H) (p : M → α)
    (hc : ∀ i, 0 ≤ c i) :
    radPacketRow (radMix f p c) = ∑ i, c i • radPacketRow (f (p i)) := by
  simp only [radPacketRow,Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [radMix,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (hc i),
    Complex.coe_smul,star_trivial]

theorem radPacketErr_mix (j : ModConj H) (x : H)
    (f : α → ι → H →L[ℂ] H) (p : M → α)
    (hc : ∀ i, 0 ≤ c i) :
    radPacketErr j x (radMix f p c) = ∑ i, c i * radPacketErr j x (f (p i)) := by
  simp only [radPacketErr,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [radMix,Complex.coe_smul,radFreq_scale,norm_smul,mul_pow,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hc i)]

theorem radPacketComm_mix (a : H →L[ℂ] H) (x : H)
    (f : α → ι → H →L[ℂ] H) (p : M → α)
    (hc : ∀ i, 0 ≤ c i) :
    radPacketComm a x (radMix f p c) = ∑ i, c i * radPacketComm a x (f (p i)) := by
  simp only [radPacketComm,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [radMix,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hc i)]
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

universe uJ

/-- Strong tests on finitely many vectors suffice prior to taking the
averages. No uniform bound is required on the unaveraged row. -/
theorem StandardModular.rad_packet_local
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : H →L[ℂ] H, ‖X‖ ≤ (2+4*|C|)/2 →
      ∃ F : Finset H, ∀ (J : Type uJ) [Fintype J] (f : J → H →L[ℂ] H),
      (∀ i, f i ∈ R) → (∀ y ∈ F, ‖radWeight f y - X y‖ ≤ δ) →
      radPacketErr d.j x f ≤ δ → radPacketComm a x f < ε := by
  classical
  intro R
  have hz := stableAlgebra_vec d.codense ha
  obtain ⟨t,ht,he⟩ := hz.radLocal hx
    (show 2 ≤ 2+4*|C| from le_add_of_nonneg_right (by positivity)) (show 0 < ε/8 by positivity)
  let δ := min (t/2) (ε/8/(‖a‖^2+1))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro X hX
  obtain ⟨F,hF⟩ := he X (d.j.mirror X) hX (by rw [d.j.mirror_norm]; exact hX)
  refine ⟨F ∪ F.image d.j.J,?_⟩
  intro J _ f hf hw hs
  have hh : δ ≤ t := (min_le_left _ _).trans (half_le_self ht.le)
  have hm := hF J f (radMirror d.j f) hf (fun i => d.right_mem (hf i))
    (fun y hy => ⟨(hw y (Finset.mem_union_left _ hy)).trans hh,by
      rw [radWeight_mirror,d.j.apply,d.j.apply,← map_sub,d.j.norm]
      exact (hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))).trans hh⟩)
  have hi : ∀ b, (b - d.j.right b) x = radFreq d.j 1 x b := by
    intro b
    rw [radFreq,one_smul,sub_apply,d.right_unit]
  have hl : radBoth f (radMirror d.j f) x ≤ t := by
    change radBoth f (fun i => d.j.right (f i)) x ≤ t
    simp only [radBoth,radDist,Pi.star_apply,hi,d.freq_star]
    unfold radPacketErr at hs
    linarith only [hs.trans (min_le_left _ _)]
  have hu : radDist f (radMirror d.j f) (a x) < ε/8 :=
    (le_add_of_nonneg_right (radDist_noneg (star f) (star (radMirror d.j f)) (a x))).trans_lt (hm hl)
  change (∑ i, ‖(f i-d.j.right (f i)) (a x)‖^2) < ε/8 at hu
  have hq := (le_div_iff₀ (by positivity : 0 < ‖a‖^2+1)).mp (min_le_right (t/2) (ε/8/(‖a‖^2+1)))
  change δ * _ ≤ _ at hq
  unfold radPacketErr at hs
  refine (d.rad_commutator_sum ha.1 hf).trans_lt ?_
  linarith only [hu,hq,hd,hε,mul_le_mul_of_nonneg_left hs (sq_nonneg ‖a‖)]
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

theorem StandardModular.rad_pair_freq_limit (d : StandardModular R x) :
    Tendsto (fun w : PairOps H => radFreq d.j 1 x w.1) (pairFilter R x) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [goodPair.eventually R x,Metric.tendsto_nhds.mp (pairFilter_limit R x)
    (ε/3) (by positivity)] with w hw hu
  rw [dist_zero_right]
  exact (d.rad_pair_freq hw).trans_lt (by linarith only [hu])

theorem StandardModular.rad_pair_product_limit (d : StandardModular R x)
    (hb : b ∈ R) :
    Tendsto (fun w : PairOps H => ‖radFreq d.j 1 x (w.1*b)‖^2) (pairFilter R x)
      (𝓝 (‖radFreq d.j 1 x b‖^2)) := by
  refine rad_balanced_limit (v := fun w => w.1 (radFreq d.j 1 x b)) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [goodPair.eventually R x] with w hw
    rw [unitary_preserves_norm hw.2.1]
  · have ht := ((d.j.right b).continuous.tendsto 0).comp d.rad_pair_freq_limit
    rw [map_zero] at ht
    refine ht.congr' ?_
    filter_upwards [goodPair.eventually R x] with w hw
    have he := d.freq_product hw.1 hb 1 1
    rw [one_mul,one_smul] at he
    simp only [Function.comp_apply,he,add_sub_cancel_left]

theorem StandardModular.rad_pair_comm_limit (d : StandardModular R x)
    (ha : a ∈ R) (hz : StableVec (PairedActions R) x (a x)) (b : H →L[ℂ] H) :
    Tendsto (fun w : PairOps H => ‖(w.1*b*a-a*(w.1*b)) x‖^2) (pairFilter R x)
      (𝓝 (‖(b*a-a*b) x‖^2)) := by
  refine rad_balanced_limit (v := fun w => w.1 ((b*a-a*b) x)) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [goodPair.eventually R x] with w hw
    rw [unitary_preserves_norm hw.2.1]
  · refine (hz.comm_limit d.codense ha (b x)).congr' (Eventually.of_forall fun w => ?_)
    simp only [leftComm,sub_apply,mul_apply_eq_comp,map_sub]
    abel

theorem rad_pair_eventual {P : PairOps H → Prop} (h : ∀ᶠ w in pairFilter R x, P w) :
    ∃ η : ℝ, 0 < η ∧ ∀ w, goodPair R w → dist (actionPair x w) x < η → P w := by
  change {w | P w} ∈ pairFilter R x at h
  unfold pairFilter at h
  obtain ⟨W,hW,hw⟩ := mem_comap.mp (mem_inf_principal.mp h)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hW
  exact ⟨δ,hδ,fun w hu hv => hw (a := w) (hd hv) hu⟩

omit [DecidableEq ι] in
theorem StandardModular.rad_pair_tests (d : StandardModular R x)
    (ha : a ∈ R) (hz : StableVec (PairedActions R) x (a x))
    {f : ι → H →L[ℂ] H} (hf : ∀ i, f i ∈ R)
    (hs : radPacketErr d.j x f < δ) (ht : ε < radPacketComm a x f) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : PairOps H, goodPair R w → dist (actionPair x w) x < η →
      radPacketErr d.j x (fun i => w.1 * f i) ≤ δ ∧
        ε ≤ radPacketComm a x (fun i => w.1 * f i) := by
  have h₁ : Tendsto (fun w : PairOps H => radPacketErr d.j x (fun i => w.1 * f i))
      (pairFilter R x) (𝓝 (radPacketErr d.j x f)) :=
    tendsto_finsetSum Finset.univ (fun i _ => d.rad_pair_product_limit (hf i))
  have h₂ : Tendsto (fun w : PairOps H => radPacketComm a x (fun i => w.1 * f i))
      (pairFilter R x) (𝓝 (radPacketComm a x f)) :=
    tendsto_finsetSum Finset.univ (fun i _ => d.rad_pair_comm_limit ha hz (f i))
  apply rad_pair_eventual
  filter_upwards [h₁.eventually_lt tendsto_const_nhds hs,
    tendsto_const_nhds.eventually_lt h₂ ht] with w hw hu
  exact ⟨hw.le,hu.le⟩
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

omit [DecidableEq ι]

theorem radPacketCol_left (f : ι → H →L[ℂ] H) (ha : a ∈ unitary (H →L[ℂ] H)) :
    radPacketCol (fun i => a*f i) = radPacketCol f := by
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul,mul_assoc,← mul_assoc (star a),ha.1,one_mul]

theorem radPacketRow_left (f : ι → H →L[ℂ] H) (a : H →L[ℂ] H) :
    radPacketRow (fun i => a*f i) = a * radPacketRow f * star a := by
  rw [radPacketRow,radPacketRow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mul,mul_assoc]

theorem radPacketRow_mem {f : ι → H →L[ℂ] H} (h : ∀ i, f i ∈ R) :
    radPacketRow f ∈ R := R.sum_mem fun i _ => R.mul_mem (h i)
      (show star (f i) ∈ R from star_mem (h i))

theorem rad_packet_twist {M : Type*} [Fintype M]
    (f : ι → H →L[ℂ] H) {p : M → PairOps H} {c : M → ℝ}
    (hp : ∀ i, goodPair R (p i)) (hc : ∀ i, 0 ≤ c i) (hw : (∑ i, c i) = 1) :
    radWeight (radMix (fun k i => (p k).1 * f i) id c) =
      radPacketCol f + ∑ k, c k • ((p k).1 * radPacketRow f * star (p k).1) := by
  let g := radMix (fun k i => (p k).1 * f i) id c
  change radPacketCol g + radPacketRow g = _
  unfold g
  rw [radPacketCol_mix _ _ hc,radPacketRow_mix _ _ hc]
  have he (k : M) := radPacketCol_left f (hp k).2.1
  simp only [id_eq,he,radPacketRow_left,← Finset.sum_smul,hw,one_smul]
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

universe uJ

theorem StandardModular.rad_packet_local_mix
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : H →L[ℂ] H, ‖X‖ ≤ (2+4*|C|)/2 →
      ∃ F : Finset H, ∀ (J : Type uJ) [Fintype J] (f : J → H →L[ℂ] H),
      (∀ i, f i ∈ R) → ∀ D, RadMixLimit R x (radPacketRow f) D →
      (∀ y ∈ F, ‖(radPacketCol f+D) y - X y‖ ≤ δ) →
      radPacketErr d.j x f ≤ δ → radPacketComm a x f < ε := by
  classical
  intro R
  obtain ⟨t,ht,he⟩ := d.rad_packet_local hx ha C (half_pos hε)
  refine ⟨t/2,half_pos ht,?_⟩
  intro X hX
  obtain ⟨F,hF⟩ := he X hX
  refine ⟨F,?_⟩
  intro J _ f hf D hd hw hs
  by_contra! hu
  obtain ⟨ρ,hρ,hg⟩ := d.rad_pair_tests ha.1 (stableAlgebra_vec d.codense ha) hf
    (hs.trans_lt (half_lt_self ht)) ((half_lt_self hε).trans_le hu)
  obtain ⟨M,hM,p,c,hp,hc,h₁,h₂,h₃⟩ := hd (min ρ (t/2)) (lt_min hρ (half_pos ht)) F
  let g (k : M) (i : J) := (p k).1 * f i
  have hgm (k : M) (i : J) : g k i ∈ R := R.mul_mem (hp k).1 (hf i)
  have hh (k : M) : radPacketErr d.j x (g k) ≤ t ∧ ε/2 ≤ radPacketComm a x (g k) :=
    hg _ (hp k) (lt_min_iff.mp (h₂ k)).1
  have hg₁ : radPacketErr d.j x (radMix g id c) ≤ t := by
    rw [radPacketErr_mix _ _ _ _ hc]
    exact (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hh i).1 (hc i))).trans (by rw [← Finset.sum_mul,h₁,one_mul])
  have hg₂ : ε/2 ≤ radPacketComm a x (radMix g id c) := by
    rw [radPacketComm_mix _ _ _ _ hc]
    exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hh i).2 (hc i)))
  refine hg₂.not_gt (hF (M × J) _ (radMix_mem hgm id c) ?_ hg₁)
  intro y hy
  unfold g
  rw [rad_packet_twist f hp hc h₁]
  rw [← dist_eq_norm]
  refine (dist_triangle _ ((radPacketCol f + D) y) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,add_apply,add_apply,add_sub_add_left_eq_sub]
  have hw' := hw y hy
  rw [add_apply] at hw'
  exact (add_le_add ((h₃ y hy).trans (min_le_right _ _)) hw').trans_eq (add_halves t)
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

universe uJ uF

/-- A bounded weak column sum and a bounded weak limit of the averaged row
sum suffice. The averaging operator need not be defined linearly off R. -/
theorem StandardModular.rad_commutator_mix
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
      (∀ T ∈ R, RadMixLimit R x T (E T)) →
      (∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
        (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i)) →
      ∀ (J : Type uJ) [Fintype J] (α : Type uF) (l : Filter α)
      (f : α → J → H →L[ℂ] H), (∀ n i, f n i ∈ R) →
      ∀ A D : H →L[ℂ] H, ‖A‖ ≤ C → ‖D‖ ≤ C →
        RadWOT l (fun n => radPacketCol (f n)) A →
        RadWOT l (fun n => E (radPacketRow (f n))) D →
        ∀ᶠ n in l, radPacketErr d.j x (f n) ≤ δ → radPacketComm a x (f n) < ε := by
  classical
  intro R
  obtain ⟨δ,hd,he⟩ := d.rad_packet_local_mix hx ha C hε
  refine ⟨δ,hd,?_⟩
  intro E hE hlin J _ α l f hf A D hA hD hc hr
  obtain ⟨F,hF⟩ := he (A+D) (radWeak_size hA hD)
  by_contra h
  have hfq : ∃ᶠ i in l, radPacketErr d.j x (f i) ≤ δ ∧ ε ≤ radPacketComm a x (f i) := by
    change ¬∀ᶠ i in l, ¬(radPacketErr d.j x (f i) ≤ δ ∧ ε ≤ radPacketComm a x (f i))
    simpa only [not_and,not_le] using h
  let s := {i | radPacketErr d.j x (f i) ≤ δ ∧ ε ≤ radPacketComm a x (f i)}
  let m := l ⊓ 𝓟 s
  have hm : m.NeBot := frequently_iff_neBot.mp hfq
  obtain ⟨i₀,h₀⟩ := hfq.exists
  let p : α → α := fun i => if i ∈ s then i else i₀
  have hp (i : α) : p i ∈ s := by
    unfold p
    split
    · assumption
    · exact h₀
  have ht : Tendsto p m l := by
    apply (tendsto_id.mono_left (show m ≤ l from inf_le_left)).congr'
    exact eventually_inf_principal.mpr (Eventually.of_forall fun i hi => (if_pos hi).symm)
  have hsum := hc.add hr
  obtain ⟨M,hM,u,c,hc,h₁,hu⟩ := radWeak_mix
    (X := fun n (y : F) => (radPacketCol (f (p n)) + E (radPacketRow (f (p n)))) y.val)
    (Y := fun y : F => (A+D) y.val)
    (fun y z => (hsum y.val z).comp ht) hd
  let r := p ∘ u
  have hgs : radPacketErr d.j x (radMix f r c) ≤ δ := by
    rw [radPacketErr_mix _ _ _ _ hc]
    exact (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hp (u i)).1 (hc i))).trans (by rw [← Finset.sum_mul,h₁,one_mul])
  have hgt : ε ≤ radPacketComm a x (radMix f r c) := by
    rw [radPacketComm_mix _ _ _ _ hc]
    exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hp (u i)).2 (hc i)))
  refine hgt.not_gt (hF (M × J) _ (radMix_mem hf r c) _
    (hE _ (radPacketRow_mem (radMix_mem hf r c))) ?_ hgs)
  intro y hy
  rw [radPacketCol_mix _ _ hc,radPacketRow_mix _ _ hc,
    hlin M c _ (fun i => radPacketRow_mem (hf (r i))),
    ← Finset.sum_add_distrib]
  simp only [← smul_add,sum_apply,ContinuousLinearMap.smul_apply]
  exact (hu ⟨y,hy⟩).le
end PureSW
end
