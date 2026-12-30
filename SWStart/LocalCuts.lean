import SWStart.NormalDiagonal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Start with a unit vector and finitely many centralizing projections. Each refinement retains the projections already chosen. -/
def PreservesVectorState (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    (p : H →L[ℂ] H) : Prop :=
  ∀ a ∈ R, ⟪x,p (a x)⟫_ℂ = ⟪x,a (p x)⟫_ℂ

def JointCuts (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) (F : Set (H →L[ℂ] H)) : Prop :=
  ∀ p ∈ F, p ∈ R ∧ star p = p ∧ p*p = p ∧ PreservesVectorState R x p ∧
    ∀ q ∈ F, Commute p q

structure CentralStage (R : StarSubalgebra ℂ (H →L[ℂ] H)) where
  vec : H
  one : ‖vec‖ = 1
  family : Set (H →L[ℂ] H)
  finite : family.Finite
  good : JointCuts R vec family
  rad : ℝ
  pos : 0 < rad

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

def RefinesCuts (s t : CentralStage R) : Prop :=
  s.family ⊆ t.family ∧ dist s.vec t.vec + t.rad ≤ s.rad

theorem RefinesCuts.trans {s t v : CentralStage R} (h : RefinesCuts s t) (g : RefinesCuts t v) :
    RefinesCuts s v :=
  ⟨h.1.trans g.1,by linarith [h.2,g.2,dist_triangle s.vec t.vec v.vec]⟩

theorem RefinesCuts.refl (s : CentralStage R) : RefinesCuts s s := ⟨Subset.rfl,by simp⟩

def restrictRadius (s : CentralStage R) (r : ℝ) (hr : 0 < r) : CentralStage R :=
  { s with rad := min s.rad r, pos := lt_min s.pos hr }

theorem restrict_finer (s : CentralStage R) {r : ℝ} (hr : 0 < r) :
    RefinesCuts s (restrictRadius s r hr) := by
  refine ⟨Subset.rfl,?_⟩
  simp [restrictRadius]

def cutFits (s : CentralStage R) (y : H) (r : ℝ) : Prop :=
  ∃ T ∈ R, ‖T‖ ≤ 1 ∧ (∀ p ∈ s.family, Commute T p) ∧ dist (T s.vec) y < r

theorem cut_stage_decide (s : CentralStage R) (y : H) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) :
    ∃ t, RefinesCuts s t ∧ t.rad ≤ b ∧
      ((∀ u, RefinesCuts t u → cutFits u y r) ∨ (t.rad ≤ r/4 ∧ ¬ cutFits t y r)) := by
  by_cases h : ∀ u, RefinesCuts s u → cutFits u y r
  · refine ⟨restrictRadius s b hb,restrict_finer s hb,min_le_right _ _,Or.inl ?_⟩
    exact fun u hu => h u ((restrict_finer s hb).trans hu)
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  have hp : 0 < min b (r/4) := lt_min hb (by positivity)
  refine ⟨restrictRadius u _ hp,hu.trans (restrict_finer u hp),?_,Or.inr ⟨?_,hn⟩⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

def stageTol (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem stageTol_pos (n : ℕ) : 0 < stageTol n := by unfold stageTol; positivity

def cutDecision (s : CentralStage R) (y : H) (r : ℝ) : Prop :=
  (∀ u, RefinesCuts s u → cutFits u y r) ∨ (s.rad ≤ r/4 ∧ ¬ cutFits s y r)

theorem cut_sequence [SeparableSpace H] (a : CentralStage R) :
    ∃ f : ℕ → CentralStage R, (∀ i j, i ≤ j → RefinesCuts (f i) (f j)) ∧
    (∀ i, dist (f i).vec (f (i+1)).vec + (f (i+1)).rad ≤ (f i).rad/2) ∧
    ∀ i k : ℕ, ∃ n, cutDecision (f n) (denseSeq H i) (stageTol k) := by
  let g (s : CentralStage R) := restrictRadius s (s.rad/2) (half_pos s.pos)
  choose step hs _ hd using fun (s : CentralStage R) (n : ℕ) =>
    cut_stage_decide (g s) (denseSeq H (Nat.unpair n).1)
      (stageTol_pos (Nat.unpair n).2) (stageTol_pos n)
  let f : ℕ → CentralStage R := Nat.rec a (fun n s => step s n)
  have he (n) : f (n+1) = step (f n) n := rfl
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    induction j, h using Nat.le_induction with
    | base => exact RefinesCuts.refl _
    | succ j _ ih =>
      rw [he]
      exact ih.trans ((restrict_finer _ (half_pos (f j).pos)).trans (hs _ _))
  · intro i
    rw [he]
    exact (hs (f i) i).2.trans (min_le_right _ _)
  · intro i k
    refine ⟨Nat.pair i k+1,?_⟩
    have hh := hd (f (Nat.pair i k)) (Nat.pair i k)
    rw [Nat.unpair_pair] at hh
    exact hh

theorem stage_converges {f : ℕ → CentralStage R}
    (hm : ∀ i j, i ≤ j → RefinesCuts (f i) (f j))
    (hs : ∀ i, dist (f i).vec (f (i+1)).vec + (f (i+1)).rad ≤ (f i).rad/2) :
    ∃ x : H, Tendsto (fun i => (f i).vec) atTop (𝓝 x) ∧ ‖x‖ = 1 ∧
      ∀ i, dist (f i).vec x ≤ (f i).rad/2 := by
  have hb (n : ℕ) : (f n).rad ≤ (f 0).rad * (1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      linarith [hs n,dist_nonneg (x := (f n).vec) (y := (f (n+1)).vec)]
  have hh : CauchySeq (fun i => (f i).vec) := by
    apply cauchySeq_of_le_geometric (1/2) (f 0).rad (by norm_num)
    intro n
    exact le_trans (by linarith [hs n,(f (n+1)).pos,(f n).pos] :
      dist (f n).vec (f (n+1)).vec ≤ (f n).rad) (hb n)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hh
  refine ⟨x,hx,tendsto_nhds_unique_of_eventuallyEq hx.norm tendsto_const_nhds
    (Eventually.of_forall fun i => (f i).one),fun i => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds (x := (f i).vec)).dist hx)
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact (dist_triangle _ (f (i+1)).vec _).trans (by
    linarith [(hm (i+1) n hn).2,hs i,(f n).pos])

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem cuts_at_limit {f : ℕ → CentralStage R} {x : H}
    (hm : ∀ i j, i ≤ j → RefinesCuts (f i) (f j))
    (hx : Tendsto (fun i => (f i).vec) atTop (𝓝 x)) :
    JointCuts R x (⋃ i, (f i).family) := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨ha,hb,hc,_⟩ := (f i).good p hi
  refine ⟨ha,hb,hc,?_,?_⟩
  · intro T hT
    refine tendsto_nhds_unique_of_eventuallyEq
      (hx.inner (𝕜 := ℂ) ((p.continuous.tendsto _).comp ((T.continuous.tendsto _).comp hx)))
      (hx.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp ((p.continuous.tendsto _).comp hx))) ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact ((f n).good p ((hm i n hn).1 hi)).2.2.2.1 T hT
  · intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact ((f (max i j)).good p ((hm i _ (le_max_left i j)).1 hi)).2.2.2.2
      q ((hm j _ (le_max_right i j)).1 hj)

omit [CompleteSpace H] in
theorem clm_dist_contract {T : H →L[ℂ] H} (hn : ‖T‖ ≤ 1) (x y : H) :
    dist (T x) (T y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

theorem persist_at_stage {s : CentralStage R} {x w : H} {r : ℝ} (hr : 0 < r)
    (hd : cutDecision s w r) (hs : dist s.vec x ≤ s.rad/2)
    {d : H →L[ℂ] H} (hR : d ∈ R) (hn : ‖d‖ ≤ 1)
    (hc : ∀ p ∈ s.family, Commute d p) (hw : dist (d x) w < r/2) :
    ∀ u, RefinesCuts s u → cutFits u w r := by
  rcases hd with h|⟨ht,h⟩
  · exact h
  exfalso
  apply h
  refine ⟨d,hR,hn,hc,?_⟩
  exact (dist_triangle _ (d x) _).trans_lt (by
    linarith only [clm_dist_contract hn s.vec x,hs,ht,hw,hr])

theorem centered_right_contraction {p : H →L[ℂ] H} {x : H}
    (hp : star p = p) (hi : p*p = p) (hc : PreservesVectorState R x p)
    (hm : p ∈ R) {T} (hT : T ∈ R) : ‖T (p x)‖ ≤ ‖T x‖ := by
  have ha : star T*T ∈ R := R.mul_mem (show star T ∈ R from star_mem hT) hT
  have h := hc (star T*T*p) (R.mul_mem ha hm)
  simp only [mul_apply_eq_comp] at h
  rw [← mul_apply_eq_comp p p,hi] at h
  have hh : ⟪T (p x),T (p x)⟫_ℂ = ⟪T x,T (p x)⟫_ℂ := by
    rw [adj_pair T,adj_pair T,adj_pair p,hp]
    exact h
  by_cases hz : ‖T (p x)‖ = 0
  · rw [hz];exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  rw [← sq,← inner_self_eq_norm_sq (𝕜 := ℂ),hh]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem cut_defect_estimate {p d T : H →L[ℂ] H} {x : H}
    (hp : star p = p) (hi : p*p = p) (hc : PreservesVectorState R x p)
    (hm : p ∈ R) (hd : d ∈ R) (ht : T ∈ R) (he : Commute T p) :
    dist (d (p x)) (p (d x)) ≤ 2 * dist (d x) (T x) := by
  have h : dist (d (p x)) (T (p x)) ≤ dist (d x) (T x) := by
    rw [dist_eq_norm,dist_eq_norm,← sub_apply,← sub_apply]
    exact centered_right_contraction hp hi hc hm (R.sub_mem hd ht)
  rw [← mul_apply_eq_comp T,he.eq,mul_apply_eq_comp] at h
  exact (dist_triangle _ (p (T x)) _).trans (by
    linarith only [h,dist_comm (T x) (d x),clm_dist_contract (projection_contracts hp hi) (T x) (d x)])

/-- Local perturbations take place only in the corners of the prescribed finite family of projections, at any sufficiently small tolerance. -/
def LocalCutProperty (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ x : H, ‖x‖ = 1 → ∀ d ∈ R, star d = d → d*d = d →
    ¬ PreservesVectorState R x d →
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Set (H →L[ℂ] H), F.Finite → JointCuts R x F →
      (∀ p ∈ F, Commute d p) → ∀ δ : ℝ, 0 < δ →
        ∃ (v : H) (p : H →L[ℂ] H), ‖v‖ = 1 ∧ dist x v < δ ∧
          JointCuts R v (insert p F) ∧ ε ≤ dist (d (p v)) (p (d v))

theorem stable_projection [SeparableSpace H] (h : LocalCutProperty R)
    {x : H} (hx : ‖x‖ = 1) {f : ℕ → CentralStage R}
    (hc : JointCuts R x (⋃ i, (f i).family))
    (hl : ∀ i, dist (f i).vec x ≤ (f i).rad/2)
    (ha : ∀ i k : ℕ, ∃ n, cutDecision (f n) (denseSeq H i) (stageTol k))
    {d : H →L[ℂ] H} (hd : d ∈ R) (hs : star d = d) (hi : d*d = d)
    (he : ∀ p ∈ ⋃ i, (f i).family, Commute d p) : PreservesVectorState R x d := by
  by_contra hn
  obtain ⟨ε,hε,hw⟩ := h x hx d hd hs hi hn
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/8 by positivity)
  let r := stageTol k
  have hr : 0 < r := stageTol_pos k
  have hr' : r < ε/8 := hk
  obtain ⟨i,hii⟩ := (denseRange_denseSeq H).exists_dist_lt (d x) (half_pos hr)
  obtain ⟨n,hdec⟩ := ha i k
  let s := f n
  have sub : s.family ⊆ ⋃ i, (f i).family := subset_iUnion (fun i => (f i).family) n
  have hj : JointCuts R x s.family := fun p hp =>
    ⟨(hc p (sub hp)).1,(hc p (sub hp)).2.1,(hc p (sub hp)).2.2.1,
      (hc p (sub hp)).2.2.2.1,fun q hq => (hc p (sub hp)).2.2.2.2 q (sub hq)⟩
  have hcd (p) (hp : p ∈ s.family) := he p (sub hp)
  have hf := persist_at_stage hr hdec (hl n) hd (projection_contracts hs hi) hcd hii
  obtain ⟨v,p,hv,hclose,hgood,hbig⟩ := hw s.family s.finite hj hcd _
    (lt_min hr (show 0 < s.rad/4 from by have := s.pos;positivity))
  let u : CentralStage R := ⟨v,hv,insert p s.family,s.finite.insert _,hgood,
    s.rad/4,by have := s.pos;positivity⟩
  have hsu : RefinesCuts s u := by
    refine ⟨subset_insert _ _,?_⟩
    change dist s.vec v + s.rad/4 ≤ s.rad
    linarith only [show dist s.vec x ≤ s.rad/2 from hl n,dist_triangle s.vec x v,
      lt_of_lt_of_le hclose (min_le_right _ _)]
  obtain ⟨T,hT,_,hTp,hTv⟩ := hf u hsu
  obtain ⟨hp,hp',hp'',hpc,_⟩ := hgood p (mem_insert _ _)
  have hh := cut_defect_estimate hp' hp'' hpc hp hd hT (hTp p (mem_insert _ _))
  have hq : dist (d v) (T v) ≤ dist (d v) (d x) + dist (d x) (denseSeq H i) +
      dist (denseSeq H i) (T v) := dist_triangle4 _ _ _ _
  change dist (T v) (denseSeq H i) < r at hTv
  change dist (d x) (denseSeq H i) < r/2 at hii
  rw [dist_comm (T v)] at hTv
  have hvx := clm_dist_contract (projection_contracts hs hi) v x
  rw [dist_comm v x] at hvx
  have h1 : dist (d v) (T v) < 3*r := by
    exact hq.trans_lt (by linarith only [hvx,hTv,hii,hr,lt_of_lt_of_le hclose (min_le_left _ _)])
  have h2 : ε ≤ 2 * dist (d v) (T v) := hbig.trans hh
  linarith only [h1,h2,hr',hε]

end PureSW
end