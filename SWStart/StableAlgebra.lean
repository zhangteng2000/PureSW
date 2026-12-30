import SWStart.ModConj
import SWStart.StandardPair

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

abbrev PairOps (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) × (H →L[ℂ] H)

def goodPair (R : StarSubalgebra ℂ (H →L[ℂ] H)) (w : PairOps H) : Prop :=
  w.1 ∈ R ∧ w.1 ∈ unitary (H →L[ℂ] H) ∧
  w.2 ∈ commutantAlgebra R ∧ w.2 ∈ unitary (H →L[ℂ] H)

def actionPair (z : H) (w : PairOps H) := (w.1*w.2) z

def pairFilter (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Filter (PairOps H) :=
  comap (actionPair x) (𝓝 x) ⊓ 𝓟 {w | goodPair R w}

theorem goodPair.eventually (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    ∀ᶠ w in pairFilter R x, goodPair R w :=
  le_principal_iff.mp (show pairFilter R x ≤ 𝓟 {w | goodPair R w} from inf_le_right)

theorem goodPair.paired {w : PairOps H} (h : goodPair R w) : w.1*w.2 ∈ PairedActions R :=
  ⟨w.1,h.1,h.2.1,w.2,h.2.2.1,h.2.2.2,rfl⟩

theorem pairFilter_limit (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    Tendsto (actionPair x) (pairFilter R x) (𝓝 x) :=
  tendsto_comap.mono_left inf_le_left

theorem stable_iff_limit :
    StableVec (PairedActions R) x z ↔ Tendsto (actionPair z) (pairFilter R x) (𝓝 z) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    filter_upwards [goodPair.eventually R x,Metric.tendsto_nhds.mp
      (pairFilter_limit R x) δ hδ] with w hw he
    exact hd _ hw.paired he
  · intro h ε hε
    have he : {w | dist (actionPair z w) z < ε} ∈ pairFilter R x :=
      Metric.tendsto_nhds.mp h ε hε
    unfold pairFilter at he
    obtain ⟨W,hW,hw⟩ := mem_comap.mp (mem_inf_principal.mp he)
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨δ,hδ,?_⟩
    rintro _ ⟨u,hu,hu',v,hv,hv',rfl⟩ h
    exact hw (a := (u,v)) (hd h) (show goodPair R (u,v) from ⟨hu,hu',hv,hv'⟩)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

omit [CompleteSpace H] in
theorem strong_zero_closed {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H}
    {C : ℝ} (hc : 0 < C) (hb : ∀ᶠ i in l, ∀ y, ‖T i y‖ ≤ C * ‖y‖) :
    IsClosed {v : H | Tendsto (fun i => T i v) l (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro v hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hv (ε / 2 / C) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hc,mul_comm] at he
  filter_upwards [hb,Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)] with i hi hh
  rw [dist_zero_right] at hh ⊢
  have h := (hi (v-y)).trans_lt he
  rw [map_sub] at h
  linarith only [h,hh,norm_sub_norm_le (T i v) (T i y)]

def stableSpace (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H where
  carrier := {z | StableVec (PairedActions R) x z}
  zero_mem' := by
    intro ε hε
    exact ⟨1,one_pos,fun w _ _ => by simpa using hε⟩
  add_mem' := by
    intro v w hv hw
    apply stable_iff_limit.mpr
    rw [show actionPair (v+w) = fun i => actionPair v i + actionPair w i from
      funext (fun i => map_add (i.1*i.2) _ _)]
    exact (stable_iff_limit.mp hv).add (stable_iff_limit.mp hw)
  smul_mem' := by
    intro c v hv
    apply stable_iff_limit.mpr
    rw [show actionPair (c • v) = fun i => c • actionPair v i from
      funext (fun i => map_smul (i.1*i.2) _ _)]
    exact (stable_iff_limit.mp hv).const_smul c

theorem stableSpace_closed (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    IsClosed (stableSpace R x : Set H) := by
  let T (w : PairOps H) := w.1*w.2 - 1
  have h : ∀ᶠ w in pairFilter R x, ∀ v, ‖T w v‖ ≤ 2*‖v‖ := by
    filter_upwards [goodPair.eventually R x] with w hw
    intro v
    rw [show T w = w.1*w.2-1 from rfl,sub_apply,one_apply_eq_self,two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [paired_norm _ hw.paired])
  have e : (stableSpace R x : Set H) =
      {v : H | Tendsto (fun w => T w v) (pairFilter R x) (𝓝 0)} := by
    ext v
    change StableVec (PairedActions R) x v ↔ _
    rw [stable_iff_limit,tendsto_iff_norm_sub_tendsto_zero]
    simp only [mem_setOf,T,sub_apply,one_apply_eq_self,actionPair,
      ← tendsto_zero_iff_norm_tendsto_zero]
  rw [e]
  exact strong_zero_closed (by norm_num) h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

def leftComm (a : H →L[ℂ] H) (w : PairOps H) := w.1*a - a*w.1

theorem goodPair.comm_bound {w : PairOps H} (h : goodPair R w) (a : H →L[ℂ] H) (v : H) :
    ‖leftComm a w v‖ ≤ (2*‖a‖+1)*‖v‖ := by
  rw [leftComm,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  apply (norm_sub_le _ _).trans
  rw [unitary_preserves_norm h.2.1]
  have h' := a.le_opNorm (w.1 v)
  rw [unitary_preserves_norm h.2.1] at h'
  linarith only [h',a.le_opNorm v,norm_nonneg v]

theorem goodPair.comm_norm {w : PairOps H} (h : goodPair R w)
    (ha : a ∈ R) (v : H) :
    ‖leftComm a w v‖ = ‖actionPair (a v) w - a (actionPair v w)‖ := by
  rw [← unitary_preserves_norm h.2.2.2,← mul_apply_eq_comp,leftComm,mul_sub,
    ← mul_assoc, (commutant_iff.mp h.2.2.1 _ h.1).eq,← mul_assoc w.2 a,
    (commutant_iff.mp h.2.2.1 _ ha).eq,
    mul_assoc a w.2, (commutant_iff.mp h.2.2.1 _ h.1).eq,sub_apply,
    mul_apply_eq_comp (w.1*w.2),mul_apply_eq_comp a]
  rfl

theorem StableVec.comm_limit (hz : StableVec (PairedActions R) x (a x))
    (hc : OrbitDense (commutantAlgebra R) x) (ha : a ∈ R) (v : H) :
    Tendsto (fun w => leftComm a w v) (pairFilter R x) (𝓝 0) := by
  have hx : Tendsto (fun w => leftComm a w x) (pairFilter R x) (𝓝 0) := by
    have h := ((stable_iff_limit.mp hz).sub
      ((a.continuous.tendsto x).comp (pairFilter_limit R x))).norm
    rw [sub_self,norm_zero] at h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply h.congr'
    filter_upwards [goodPair.eventually R x] with w hw
    exact (hw.comm_norm ha x).symm
  apply DenseRange.induction_on hc (p := fun z => Tendsto (fun w => leftComm a w z)
    (pairFilter R x) (𝓝 0)) v
  · apply strong_zero_closed (C := 2*‖a‖+1) (by positivity)
    filter_upwards [goodPair.eventually R x] with w hw
    exact hw.comm_bound a
  intro b
  have h := (b.val.continuous.tendsto 0).comp hx
  rw [map_zero] at h
  apply h.congr'
  filter_upwards [goodPair.eventually R x] with w hw
  have he : leftComm a w ∈ R := R.sub_mem (R.mul_mem hw.1 ha) (R.mul_mem ha hw.1)
  exact DFunLike.congr_fun (commutant_iff.mp b.property _ he).eq x

theorem StableVec.apply_stable (hz : StableVec (PairedActions R) x (a x))
    (hc : OrbitDense (commutantAlgebra R) x) (ha : a ∈ R)
    (hv : StableVec (PairedActions R) x z) : StableVec (PairedActions R) x (a z) := by
  have h : Tendsto (fun w => actionPair (a z) w - a (actionPair z w))
      (pairFilter R x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp (hz.comm_limit hc ha z)).congr'
    filter_upwards [goodPair.eventually R x] with w hw
    exact hw.comm_norm ha z
  have h' := h.add ((a.continuous.tendsto z).comp (stable_iff_limit.mp hv))
  rw [zero_add] at h'
  apply stable_iff_limit.mpr
  simpa only [Function.comp_apply,sub_add_cancel] using h'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

instance stableComplete (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    CompleteSpace (stableSpace R x) :=
  (stableSpace_closed R x).completeSpace_coe

def stableProjection (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :=
  (stableSpace R x).starProjection

theorem stableProjection_fixed (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    stableProjection R x x = x :=
  Submodule.starProjection_eq_self_iff.mpr
    (show x ∈ stableSpace R x from stable_iff_limit.mpr (pairFilter_limit R x))

theorem stableProjection_star (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    star (stableProjection R x) = stableProjection R x := by
  exact (pairGram_proj _).1

theorem commute_stableProjection (hc : OrbitDense (commutantAlgebra R) x)
    (ha : a ∈ R) (hx : StableVec (PairedActions R) x (a x))
    (hs : StableVec (PairedActions R) x (star a x)) : Commute a (stableProjection R x) := by
  let K := stableSpace R x
  change a * K.starProjection = K.starProjection * a
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (show a (K.starProjection v) ∈ K from hx.apply_stable hc ha (K.starProjection_apply_mem v))
  rw [← map_sub]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  rw [← star_star a,← adj_pair]
  exact (Submodule.mem_orthogonal _ _).mp (K.sub_starProjection_mem_orthogonal v)
    _ (hs.apply_stable hc (star_mem ha) hw)

def stableAlgebra (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :=
  R ⊓ StarSubalgebra.centralizer ℂ ({stableProjection R x} : Set (H →L[ℂ] H))

theorem stableAlgebra_iff (hc : OrbitDense (commutantAlgebra R) x) :
    a ∈ stableAlgebra R x ↔ a ∈ R ∧ StableVec (PairedActions R) x (a x) ∧
      StableVec (PairedActions R) x (star a x) := by
  let P := stableProjection R x
  have h (b : H →L[ℂ] H) (he : b ∈ stableAlgebra R x) :
      StableVec (PairedActions R) x (b x) := by
    have hv : P * b = b * P :=
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp he.2 P (Set.mem_singleton _)).1
    change b x ∈ stableSpace R x
    apply Submodule.starProjection_eq_self_iff.mp
    change P (b x) = b x
    rw [← mul_apply_eq_comp,hv,mul_apply_eq_comp,show P x = x from stableProjection_fixed R x]
  refine ⟨fun ha => ⟨ha.1,h _ ha,h _ (star_mem ha)⟩,?_⟩
  rintro ⟨ha,hx,hs⟩
  refine ⟨ha,(StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
  intro b hb
  have he := (commute_stableProjection hc ha hx hs).eq.symm
  rw [Set.mem_singleton_iff.mp hb,stableProjection_star]
  exact ⟨he,he⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem stableAlgebra_centralizer (S : Set (H →L[ℂ] H)) (x : H) :
    let R := StarSubalgebra.centralizer ℂ S
    stableAlgebra R x = StarSubalgebra.centralizer ℂ (insert (stableProjection R x) S) := by
  intro R
  let p := stableProjection R x
  apply SetLike.ext
  intro a
  change a ∈ R ∧ a ∈ StarSubalgebra.centralizer ℂ ({p} : Set (H →L[ℂ] H)) ↔ _
  unfold R
  rw [StarSubalgebra.mem_centralizer_iff,StarSubalgebra.mem_centralizer_iff,
      StarSubalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
  exact and_comm

theorem stableAlgebra_vec (hc : OrbitDense (commutantAlgebra R) x)
    (ha : a ∈ stableAlgebra R x) : StableVec (PairedActions R) x (a x) :=
  ((stableAlgebra_iff hc).mp ha).2.1

theorem StableVec.opposite_exact (hx : ‖x‖ = 1)
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (he : a x = b x) (he' : star a x = star b x) : a z = b z := by
  by_contra h
  have hε : 0 < ‖a z-b z‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  let C := ‖a‖*‖a‖+‖b‖*‖b‖
  obtain ⟨δ,hδ,hd⟩ := hz.paired_columns hx C hε
  have h₁ : ‖star a*a‖ ≤ C := by
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have h₂ : ‖a*star a‖ ≤ C := by
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have h₃ : ‖star b*b‖ ≤ C := by
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have h₄ : ‖b*star b‖ ≤ C := by
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have hh := hd Unit (fun _ => a) (fun _ => b) (fun _ => ha) (fun _ => hb)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) (by simpa using h₄)
    (by simpa [sub_apply,he,he'] using hδ.le)
  simp only [Fintype.sum_unique,sub_apply] at hh
  exact (not_lt_of_ge (le_add_of_nonneg_right (sq_nonneg _))) hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem OrbitDense.separate (hd : OrbitDense (commutantAlgebra R) x)
    (ha : a ∈ R) (hb : b ∈ R) (he : a x = b x) : a = b := by
  apply ContinuousLinearMap.ext
  intro v
  apply DenseRange.induction_on hd (p := fun z => a z = b z) v
    (isClosed_eq a.continuous b.continuous)
  intro c
  rw [← mul_apply_eq_comp a,← mul_apply_eq_comp b,← (commutant_iff.mp c.property _ ha).eq,
    ← (commutant_iff.mp c.property _ hb).eq,mul_apply_eq_comp,mul_apply_eq_comp,he]

theorem PlaneData.root_fixed (d : PlaneData R x) (hy : saDefect R x y = 0) :
    d.F y = y := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  have hp : 0 ≤ d.F := by rw [d.root]; exact CFC.sqrt_nonneg _
  have he : d.F (d.F y) = y := by
    rw [← mul_apply_eq_comp,d.pair.defect,sub_apply,mul_apply_eq_comp,hy,
      map_zero,sub_zero,one_apply_eq_self]
  have h := qv_squares (CFC.sqrt d.F) (d.F y-y)
  have e : d.F (d.F y-y) = -(d.F y-y) := by rw [map_sub,he,neg_sub]
  rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp,
    qv,e,inner_neg_right,map_neg,inner_self_eq_norm_sq] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

theorem StandardModular.mirror_fixed (d : StandardModular R x) (ha : a ∈ R)
    (hy : saDefect R x (a x) = 0) : d.j.J (star a x) = a x := by
  have hi := plane_square_injective d.dense d.codense
  rw [← d.pair.defect] at hi
  apply hi
  rw [mul_apply_eq_comp,mul_apply_eq_comp,d.fj,saDefect_left x (show star a ∈ R from star_mem ha),
    star_star,sub_apply,one_apply_eq_self,hy,sub_zero,d.root_fixed hy,d.root_fixed hy]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem StandardModular.stable_commute
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S)
    (hy : saDefect (StarSubalgebra.centralizer ℂ S) x (a x) = 0)
    (hb : b ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x) : Commute a b := by
  let R := StarSubalgebra.centralizer ℂ S
  have hb' : b ∈ R := hb.1
  let c := d.j.mirror (star a)
  have hc : c ∈ commutantAlgebra R := d.mirror_left _ (star_mem ha)
  have he : a x = c x := by rw [show c = d.j.mirror (star a) from rfl,d.j.apply,
    d.fixed,d.mirror_fixed ha hy]
  have he' : star a x = star c x := by
    have h := congrArg d.j.J (d.mirror_fixed ha hy)
    unfold c
    rw [d.j.star_mirror,star_star,d.j.apply,d.fixed,← h,d.j.invol]
  have h := (stableAlgebra_vec d.codense hb).opposite_exact hx ha hc he he'
  apply d.codense.separate (R.mul_mem ha hb') (R.mul_mem hb' ha)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h,← mul_apply_eq_comp c,
    (commutant_iff.mp hc _ hb').eq,mul_apply_eq_comp,he]

theorem StandardModular.balance_of_defect (d : StandardModular R x)
    (ha : a ∈ R) (hs : star a = a) (hy : saDefect R x (a x) = 0) (hb : b ∈ R) :
    ⟪a x,b x⟫_ℂ = ⟪x,b (a x)⟫_ℂ := by
  have h := d.mirror_fixed ha hy
  rw [hs] at h
  have hm : d.j.mirror a x = a x := by rw [d.j.apply,d.fixed,h]
  rw [← hm,adj_pair (d.j.mirror a),d.j.star_mirror,hs,
    ← mul_apply_eq_comp (d.j.mirror a),
    (commutant_iff.mp (d.mirror_left a ha) _ hb).eq,mul_apply_eq_comp]

end PureSW
end
