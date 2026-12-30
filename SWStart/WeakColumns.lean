import SWStart.StableFlow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure RadSlice (X : H →L[ℂ] H) (t : ℝ) (p : H →L[ℂ] H) : Prop where
  self : star p = p
  idem : p*p = p
  comm : ∀ a, Commute X a → Commute X (star a) → Commute p a
  high : ∀ z : H, p z = z → t * ‖z‖^2 ≤ qv X z
  low : ∀ z : H, p z = 0 → qv X z ≤ t * ‖z‖^2

variable {X p : H →L[ℂ] H} {t : ℝ}

theorem radSlice_exists (hX : star X = X) (t : ℝ) : ∃ p, RadSlice X t p := by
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
  refine ⟨p,hp,hi,fun a h h' => hc a (hf _ h) (hf _ h'),?_,?_⟩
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

open scoped RealSpace

variable {α : Type*} {l : Filter α} [l.NeBot]

theorem radWeak_eval {X : α → ι → H} {Y : ι → H}
    (h : ∀ j z, Tendsto (fun i => ⟪z,X i j⟫_ℂ) l (𝓝 ⟪z,Y j⟫_ℂ))
    (f : (ι → H) →L[ℝ] ℝ) : Tendsto (fun i => f (X i)) l (𝓝 (f Y)) := by
  let g (j : ι) : H →L[ℝ] ℝ := f.comp (ContinuousLinearMap.single ℝ (fun _ : ι => H) j)
  have hg (j : ι) : Tendsto (fun i => g j (X i j)) l (𝓝 (g j (Y j))) := by
    let z := (InnerProductSpace.toDual ℝ H).symm (g j)
    have he (v : H) : (⟪z,v⟫_ℂ).re = g j v := by
      rw [← show ⟪z,v⟫_ℝ = (⟪z,v⟫_ℂ).re from real_inner_eq_re_inner ℂ z v]
      exact InnerProductSpace.toDual_symm_apply
    have hr := Complex.continuous_re.continuousAt.tendsto.comp (h j z)
    simpa only [Function.comp_def,he] using hr
  have hs (w : ι → H) : ∑ j, g j (w j) = f w := by
    change ∑ j, f (Pi.single j (w j)) = f w
    rw [← map_sum]
    congr 1
    ext j
    simp only [Finset.sum_apply,Finset.sum_pi_single,Finset.mem_univ,if_true]
  simpa only [hs] using tendsto_finset_sum Finset.univ (fun j _ => hg j)

theorem radWeak_hull {X : α → ι → H} {Y : ι → H}
    (h : ∀ j z, Tendsto (fun i => ⟪z,X i j⟫_ℂ) l (𝓝 ⟪z,Y j⟫_ℂ)) :
    Y ∈ closure (convexHull ℝ (range X)) := by
  by_contra hn
  obtain ⟨f,t,hf,hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (range X)).closure isClosed_closure hn
  obtain ⟨i,hi⟩ := ((radWeak_eval h f).eventually (gt_mem_nhds hf)).exists
  have hi' : f (X i) < t := hi
  exact (hb _ (subset_closure (subset_convexHull ℝ _ (mem_range_self i)))).not_ge hi'.le
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y p q : H →L[ℂ] H} {t : ℝ}

theorem RadSlice.mem {S : Set (H →L[ℂ] H)} (hp : RadSlice X t p)
    (hx : X ∈ StarSubalgebra.centralizer ℂ S) : p ∈ StarSubalgebra.centralizer ℂ S := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  obtain ⟨h,h'⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).mp hx _ ha
  exact ⟨(hp.comm _ h.symm h'.symm).symm,
    (hp.comm _ h'.symm (by rw [star_star]; exact h.symm)).symm⟩

theorem RadSlice.contract (hp : RadSlice X t p) (x : H) : ‖p x‖ ≤ ‖x‖ :=
  (p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (projection_contracts hp.self hp.idem))

theorem RadSlice.compl_contract (hp : RadSlice X t p) (x : H) : ‖(1-p) x‖ ≤ ‖x‖ := by
  have hs : star (1-p) = 1-p := by rw [star_sub,star_one,hp.self]
  have hi : (1-p)*(1-p) = 1-p := by rw [sub_mul,one_mul,mul_sub,mul_one,hp.idem,sub_self,sub_zero]
  exact ((1-p).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (projection_contracts hs hi))

theorem RadSlice.move (hp : RadSlice X t p) (Y : H →L[ℂ] H)
    (hc : Commute p Y) (x : H) : qv Y (p x) ≤ ‖p x‖ * ‖Y x‖ := by
  have he : ⟪p x,Y (p x)⟫_ℂ = ⟪p x,Y x⟫_ℂ := by
    rw [← mul_apply_eq_comp Y p,← hc.eq,mul_apply_eq_comp,
      ← show ⟪p (p x),Y x⟫_ℂ = ⟪p x,p (Y x)⟫_ℂ by rw [adj_pair,hp.self],
      ← mul_apply_eq_comp,hp.idem]
  unfold qv
  rw [he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem RadSlice.upper (hp : RadSlice X t p) (hs : star X = X) (x : H) :
    t * ‖p x‖ ≤ ‖p (X x)‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (p x)) with h | h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h
  have hi := hp.high (p x) (by rw [← mul_apply_eq_comp,hp.idem])
  have hc := hp.comm X (.refl _) (by rw [hs])
  have hm : qv X (p x) ≤ ‖p x‖ * ‖X (p x)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [← mul_apply_eq_comp p X,hc.eq,mul_apply_eq_comp]
  exact (le_of_eq (show ‖p x‖ * (t * ‖p x‖) = t * ‖p x‖ ^ 2 by ring)).trans (hi.trans hm)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α : Type*} {l : Filter α} [l.NeBot]

theorem radWeak_mix {X : α → ι → H} {Y : ι → H}
    (h : ∀ j z, Tendsto (fun i => ⟪z,X i j⟫_ℂ) l (𝓝 ⟪z,Y j⟫_ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (a : K → α) (w : K → ℝ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ j, ‖(∑ k, w k • X (a k) j) - Y j‖ < ε := by
  obtain ⟨Z,hZ,hd⟩ := Metric.mem_closure_iff.mp (radWeak_hull h) ε hε
  obtain ⟨K,hK,w,U,hw,h₁,hU,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hZ
  choose a ha using hU
  refine ⟨K,hK,a,w,hw,h₁,?_⟩
  rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hε] at hd
  intro j
  specialize hd j
  simpa only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,ha] using hd

theorem radWeak_two {A B : α → H →L[ℂ] H} {X Y : H →L[ℂ] H}
    (ha : ∀ y z, Tendsto (fun i => ⟪z,A i y⟫_ℂ) l (𝓝 ⟪z,X y⟫_ℂ))
    (hb : ∀ y z, Tendsto (fun i => ⟪z,B i y⟫_ℂ) l (𝓝 ⟪z,Y y⟫_ℂ))
    (F : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Type) (_ : Fintype K) (a : K → α) (w : K → ℝ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∀ y ∈ F,
      ‖(∑ k, w k • A (a k) y) - X y‖ < ε ∧ ‖(∑ k, w k • B (a k) y) - Y y‖ < ε := by
  classical
  let V (i : α) : F ⊕ F → H := Sum.elim (fun y => A i y.val) (fun y => B i y.val)
  let W : F ⊕ F → H := Sum.elim (fun y => X y.val) (fun y => Y y.val)
  have h (j : F ⊕ F) (z : H) : Tendsto (fun i => ⟪z,V i j⟫_ℂ) l (𝓝 ⟪z,W j⟫_ℂ) := by
    cases j with
    | inl y => exact ha y.val z
    | inr y => exact hb y.val z
  obtain ⟨K,hK,a,w,hw,h₁,ht⟩ := radWeak_mix h hε
  exact ⟨K,hK,a,w,hw,h₁,fun y hy => ⟨ht (.inl ⟨y,hy⟩),ht (.inr ⟨y,hy⟩)⟩⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y p q : H →L[ℂ] H} {t : ℝ}

theorem radSlice_tests_aux (ht : 2 ≤ t) (hY : ‖Y‖ ≤ t/2)
    (n : ℕ) (x : H) :
    ∃ F : Finset H, ∀ (X p : H →L[ℂ] H), RadSlice X t p → star X = X →
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ v ∈ F, ‖X v - Y v‖ ≤ ρ) →
      ‖p x‖ ≤ (1/2:ℝ)^n * ‖x‖ + ρ := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨∅,fun X p hp _ ρ hρ _ => ?_⟩
    simpa using (hp.contract x).trans (le_add_of_nonneg_right hρ)
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih (Y x)
    refine ⟨insert x F,?_⟩
    intro X p hp hs ρ hρ h
    have he := hF X p hp hs ρ hρ (fun v hv => h v (Finset.mem_insert_of_mem hv))
    have hh := (hp.contract (X x - Y x)).trans (h x (Finset.mem_insert_self _ _))
    rw [map_sub] at hh
    have hb := (Y.le_opNorm x).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
    apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
    apply (hp.upper hs x).trans
    have hpw : 0 ≤ (1/2:ℝ)^n := by positivity
    rw [pow_succ]
    linarith only [he,hh,norm_sub_norm_le (p (X x)) (p (Y x)),
      mul_le_mul_of_nonneg_left hb hpw,mul_le_mul_of_nonneg_right ht hρ]

theorem radSlice_tests (ht : 2 ≤ t) (hY : ‖Y‖ ≤ t/2) (x : H)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset H, x ∈ F ∧ ∀ (X p : H →L[ℂ] H), RadSlice X t p → star X = X →
      (∀ v ∈ F, ‖X v - Y v‖ ≤ ρ) →
      ‖p x‖ ≤ 2*ρ ∧ ‖X x‖ ≤ ρ + t/2 * ‖x‖ := by
  classical
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)^n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const ‖x‖
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hρ)).exists
  obtain ⟨F,hF⟩ := radSlice_tests_aux ht hY n x
  refine ⟨insert x F,Finset.mem_insert_self _ _,?_⟩
  intro X p hp hs he
  have hm := hF X p hp hs ρ hρ.le (fun v hv => he v (Finset.mem_insert_of_mem hv))
  change (1/2:ℝ)^n*‖x‖ < ρ at hn
  constructor
  · linarith only [hm,hn]
  · linarith only [norm_sub_norm_le (X x) (Y x),he x (Finset.mem_insert_self _ _),
      (Y.le_opNorm x).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι]

def radWeight (a : ι → H →L[ℂ] H) :=
  (∑ i, star (a i) * a i) + ∑ i, a i * star (a i)

def radDist (a b : ι → H →L[ℂ] H) (x : H) : ℝ := ∑ i, ‖(a i - b i) x‖^2

def radBoth (a b : ι → H →L[ℂ] H) (x : H) : ℝ :=
  radDist a b x + radDist (star a) (star b) x

def radCompress (a : ι → H →L[ℂ] H) (p : H →L[ℂ] H) (i : ι) :=
  (1-p)*a i*(1-p)

theorem radWeight_star (a : ι → H →L[ℂ] H) : star (radWeight a) = radWeight a := by
  simp only [radWeight,star_add,star_sum,star_mul,star_star]

theorem radWeight_adj (a : ι → H →L[ℂ] H) : radWeight (star a) = radWeight a := by
  simp only [radWeight,Pi.star_apply,star_star,add_comm]

theorem radWeight_mem {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    {a : ι → H →L[ℂ] H} (ha : ∀ i, a i ∈ R) : radWeight a ∈ R :=
  R.add_mem (R.sum_mem fun i _ => R.mul_mem (show star (a i) ∈ R from star_mem (ha i)) (ha i))
    (R.sum_mem fun i _ => R.mul_mem (ha i) (show star (a i) ∈ R from star_mem (ha i)))

omit [Fintype ι] in
theorem radCompress_mem {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    {a : ι → H →L[ℂ] H} (ha : ∀ i, a i ∈ R)
    {p : H →L[ℂ] H} (hp : p ∈ R) (i : ι) : radCompress a p i ∈ R :=
  R.mul_mem (R.mul_mem (R.sub_mem R.one_mem hp) (ha i)) (R.sub_mem R.one_mem hp)

omit [Fintype ι] in
theorem radCompress_star (a : ι → H →L[ℂ] H) {p : H →L[ℂ] H} (hp : star p = p) :
    star (radCompress a p) = radCompress (star a) p := by
  funext i
  simp only [Pi.star_apply,radCompress,star_mul,star_sub,star_one,hp,mul_assoc]

theorem radWeight_qv (a : ι → H →L[ℂ] H) (x : H) :
    qv (radWeight a) x = (∑ i, ‖a i x‖^2) + ∑ i, ‖star (a i) x‖^2 := by
  simp only [qv,radWeight,add_apply,sum_apply,inner_add_right,
    inner_sum,map_add,map_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_apply_eq_comp,← adj_pair,inner_self_eq_norm_sq])
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_apply_eq_comp,← show ⟪star (a i) x,star (a i) x⟫_ℂ = ⟪x,a i (star (a i) x)⟫_ℂ by
        rw [adj_pair,star_star],inner_self_eq_norm_sq])

theorem radWeight_bound (a : ι → H →L[ℂ] H) (x : H) :
    (∑ i, ‖a i x‖^2) ≤ qv (radWeight a) x := by
  rw [radWeight_qv]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radOperatorNorm (a : ι → H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, ∑ i, ‖a i x‖^2 ≤ t*‖x‖^2) : ‖∑ i, star (a i)*a i‖ ≤ t := by
  let W := ∑ i, star (a i)*a i
  apply ContinuousLinearMap.opNorm_le_bound _ ht
  intro x
  change ‖W x‖ ≤ t*‖x‖
  rcases eq_or_lt_of_le (norm_nonneg (W x)) with he | he
  · rw [← he]
    positivity
  have hs : ‖W x‖^2 ≤ ∑ i, ‖a i (W x)‖ * ‖a i x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re ⟪W x,(∑ i, star (a i)*a i) x⟫_ℂ ≤ _
    rw [ContinuousLinearMap.sum_apply,inner_sum,map_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_apply_eq_comp,← adj_pair]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hb := (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i (W x)‖) (fun i => ‖a i x‖))
  have hm := hb.trans (mul_le_mul (h (W x)) (h x)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  exact le_trans (le_of_eq (by ring)) (hm.trans (le_of_eq (by ring)))
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι]

theorem radDist_noneg (a b : ι → H →L[ℂ] H) (x : H) : 0 ≤ radDist a b x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radDist_flip (a b : ι → H →L[ℂ] H) (x : H) : radDist a b x = radDist b a x := by
  exact Finset.sum_congr rfl fun i _ => by rw [sub_apply,sub_apply,norm_sub_rev]

theorem radTwo (v w : H) : ‖v+w‖^2 ≤ 2*(‖v‖^2+‖w‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
  nlinarith [sq_nonneg (‖v‖-‖w‖)]

theorem radDist_triangle (a b c : ι → H →L[ℂ] H) (x : H) :
    radDist a c x ≤ 2*(radDist a b x + radDist b c x) := by
  rw [radDist,radDist,radDist,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← sub_add_sub_cancel (a i) (b i) (c i),add_apply]
    exact radTwo _ _

theorem radBoth_noneg (a b : ι → H →L[ℂ] H) (x : H) : 0 ≤ radBoth a b x :=
  add_nonneg (radDist_noneg _ _ _) (radDist_noneg _ _ _)

theorem radBoth_flip (a b : ι → H →L[ℂ] H) (x : H) : radBoth a b x = radBoth b a x :=
  congrArg₂ (· + ·) (radDist_flip _ _ _) (radDist_flip _ _ _)

theorem radBoth_triangle (a b c d : ι → H →L[ℂ] H) (x : H) :
    radBoth a d x ≤ 4*(radBoth a b x + radBoth b c x + radBoth c d x) := by
  unfold radBoth
  linarith only [radDist_triangle a b d x,radDist_triangle b c d x,
    radDist_triangle (star a) (star b) (star d) x,
    radDist_triangle (star b) (star c) (star d) x,
    radDist_noneg a b x,radDist_noneg (star a) (star b) x]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y p q : H →L[ℂ] H} {t : ℝ}

variable {a b : ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem radCompress_col (ht : 0 ≤ t) (hp : RadSlice (radWeight a) t p) :
    ‖∑ i, star (radCompress a p i)*radCompress a p i‖ ≤ t := by
  apply radOperatorNorm _ ht
  intro x
  have h : p ((1-p) x) = 0 := by
    rw [sub_apply,one_apply_eq_self,map_sub,← mul_apply_eq_comp,hp.idem,sub_self]
  have hm := (radWeight_bound a ((1-p) x)).trans (hp.low _ h)
  apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hp.compl_contract x) 2) ht))
  exact Finset.sum_le_sum (fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hp.compl_contract _) 2)

theorem radCompress_row (ht : 0 ≤ t) (hp : RadSlice (radWeight a) t p) :
    ‖∑ i, radCompress a p i*star (radCompress a p i)‖ ≤ t := by
  have h : RadSlice (radWeight (star a)) t p := by rwa [radWeight_adj]
  have he := radCompress_col ht h
  rw [← radCompress_star a hp.self] at he
  simpa only [Pi.star_apply,star_star] using he

omit [DecidableEq ι] in
theorem radCompress_residual (hp : RadSlice (radWeight a) t p) (x : H) :
    radDist a (radCompress a p) x ≤
      2*((∑ i, ‖p (a i x)‖^2)+ (∑ i, ‖a i (p x)‖^2)) := by
  unfold radDist
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (a i-radCompress a p i) x = p (a i x) + (1-p) (a i (p x)) := by
    simp only [radCompress,sub_apply,one_apply_eq_self,mul_apply_eq_comp,map_sub]
    abel
  rw [he]
  exact (radTwo _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (hp.compl_contract _) 2)) (by norm_num))

omit [DecidableEq ι] in
theorem radCompress_left (hp : RadSlice (radWeight a) t p)
    (hc : ∀ i, Commute p (b i)) (x : H) :
    (∑ i, ‖p (a i x)‖^2) ≤ 2*(radDist a b x + ∑ i, ‖b i (p x)‖^2) := by
  unfold radDist
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : p (a i x) = p ((a i - b i) x) + b i (p x) := by
    rw [sub_apply,map_sub,← mul_apply_eq_comp p (b i),(hc i).eq,mul_apply_eq_comp,
      sub_add_cancel]
  rw [he]
  exact (radTwo _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (hp.contract _) 2) le_rfl) (by norm_num))
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y p q : H →L[ℂ] H} {t : ℝ}

variable {a b : ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}

omit [DecidableEq ι]

theorem radCompress_scaled (hp : RadSlice (radWeight a) t p)
    (hW : Commute p (radWeight b)) (hc : ∀ i, Commute p (b i)) (x : H) (γ : ℂ) :
    radDist a (radCompress a p) x ≤ 4 * radDist a (γ • b) x +
      4 * ‖γ‖^2 * (‖p x‖ * ‖radWeight b x‖) + 2 * (‖p x‖ * ‖radWeight a x‖) := by
  have h₁ := hp.comm _ (Commute.refl _) (by rw [radWeight_star])
  have h₂ := (radWeight_bound a (p x)).trans (hp.move _ h₁ x)
  have h₃ := (radWeight_bound b (p x)).trans (hp.move _ hW x)
  have h₄ := radCompress_left (b := γ • b) hp (fun i => (hc i).smul_right γ) x
  simp only [Pi.smul_apply,smul_apply,norm_smul,mul_pow,← Finset.mul_sum] at h₄
  linarith only [radCompress_residual hp x,h₄,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖γ‖)]

theorem radCompress_estimate (hp : RadSlice (radWeight a) t p)
    (hW : Commute p (radWeight b)) (hc : ∀ i, Commute p (b i))
    (hc' : ∀ i, Commute p (star (b i))) (x : H) :
    radBoth a (radCompress a p) x ≤ 4*radBoth a b x +
      8*(‖p x‖*‖radWeight b x‖) + 4*(‖p x‖*‖radWeight a x‖) := by
  have h := radCompress_scaled hp hW hc x 1
  have hp' : RadSlice (radWeight (star a)) t p := by rwa [radWeight_adj]
  have hW' : Commute p (radWeight (star b)) := by rwa [radWeight_adj]
  have h' := radCompress_scaled hp' hW' hc' x 1
  simp only [one_smul,norm_one,one_pow,radWeight_adj] at h h'
  unfold radBoth
  rw [radCompress_star a hp.self]
  linarith only [h,h']

theorem radDist_intertwine (v : H →L[ℂ] H) (ha : ∀ i, Commute v (a i))
    (hb : ∀ i, Commute v (b i)) (x : H) :
    radDist a b (v x) ≤ ‖v‖^2 * radDist a b x := by
  unfold radDist
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_apply_eq_comp,← ((ha i).sub_right (hb i)).eq,mul_apply_eq_comp,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (v.le_opNorm _) 2

theorem radBoth_intertwine {v : H →L[ℂ] H}
    (hv : ∀ c ∈ R, Commute v c) (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) (x : H) :
    radBoth a b (v x) ≤ ‖v‖^2 * radBoth a b x := by
  unfold radBoth
  rw [mul_add]
  exact add_le_add (radDist_intertwine v (fun i => hv _ (ha i)) (fun i => hv _ (hb i)) x)
    (radDist_intertwine v (fun i => hv _ (star_mem (ha i))) (fun i => hv _ (star_mem (hb i))) x)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α K : Type*} [Fintype K] {u : K → α} {w : K → ℝ}
  {a b : α → ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}
omit [DecidableEq ι]

def radMix (a : α → ι → H →L[ℂ] H) (u : K → α) (w : K → ℝ)
    (j : K × ι) : H →L[ℂ] H := (Real.sqrt (w j.1) : ℂ) • a (u j.1) j.2

omit [Fintype ι] [Fintype K] in
theorem radMix_mem (ha : ∀ n j, a n j ∈ R) (u : K → α) (w : K → ℝ)
    (j : K × ι) : radMix a u w j ∈ R := R.smul_mem (ha _ _) _

omit [Fintype ι] [Fintype K] in
theorem radMix_star : star (radMix a u w) = radMix (star a) u w := by
  funext i
  simp [radMix,star_smul]

theorem radDist_mix (a b : α → ι → H →L[ℂ] H) (u : K → α) (hw : ∀ k, 0 ≤ w k)
    (x : H) :
    radDist (radMix a u w) (radMix b u w) x = ∑ k, w k * radDist (a (u k)) (b (u k)) x := by
  unfold radDist
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [radMix,← smul_sub,smul_apply,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw k)]

theorem radBoth_mix (a b : α → ι → H →L[ℂ] H) (u : K → α) (hw : ∀ k, 0 ≤ w k)
    (x : H) :
    radBoth (radMix a u w) (radMix b u w) x = ∑ k, w k * radBoth (a (u k)) (b (u k)) x := by
  simp only [radBoth,radMix_star,radDist_mix _ _ _ hw,mul_add,Finset.sum_add_distrib,
    Pi.star_apply]

theorem radWeight_mix (a : α → ι → H →L[ℂ] H) (u : K → α) (hw : ∀ k, 0 ≤ w k)
    (x : H) :
    radWeight (radMix a u w) x = ∑ k, w k • radWeight (a (u k)) x := by
  simp only [radWeight,Fintype.sum_prod_type,add_apply,sum_apply,
    smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> apply Finset.sum_congr rfl <;>
    intro i _ <;> simp only [radMix,star_smul,Complex.star_def,Complex.conj_ofReal,
      smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (hw k),
      smul_apply,Complex.coe_smul,star_trivial]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α : Type*} {l : Filter α} {a b : α → ι → H →L[ℂ] H}
  {X Y : H →L[ℂ] H} {x z : H} {δ ε : ℝ}

theorem radWeak_counter
    (ha : ∀ y v, Tendsto (fun i => ⟪v,radWeight (a i) y⟫_ℂ) l (𝓝 ⟪v,X y⟫_ℂ))
    (hb : ∀ y v, Tendsto (fun i => ⟪v,radWeight (b i) y⟫_ℂ) l (𝓝 ⟪v,Y y⟫_ℂ))
    (hbad : ∃ᶠ i in l, radBoth (a i) (b i) x ≤ δ ∧ ε ≤ radBoth (a i) (b i) z)
    (F : Finset H) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (K : Type) (_ : Fintype K) (u : K → α) (w : K → ℝ),
      radBoth (radMix a u w) (radMix b u w) x ≤ δ ∧
      ε ≤ radBoth (radMix a u w) (radMix b u w) z ∧ ∀ y ∈ F,
      ‖radWeight (radMix a u w) y - X y‖ ≤ ρ ∧
      ‖radWeight (radMix b u w) y - Y y‖ ≤ ρ := by
  classical
  let s := {i | radBoth (a i) (b i) x ≤ δ ∧ ε ≤ radBoth (a i) (b i) z}
  let m := l ⊓ 𝓟 s
  have hm : m.NeBot := frequently_iff_neBot.mp hbad
  obtain ⟨i₀,h₀⟩ := hbad.exists
  let r : α → α := fun i => if i ∈ s then i else i₀
  have hr (i : α) : r i ∈ s := by
    unfold r
    split
    · assumption
    · exact h₀
  have ht : Tendsto r m l := by
    apply (tendsto_id.mono_left (show m ≤ l from inf_le_left)).congr'
    exact eventually_inf_principal.mpr (Eventually.of_forall fun i hi => (if_pos hi).symm)
  obtain ⟨K,hK,u,w,hw,h₁,ht'⟩ := radWeak_two (A := fun i => radWeight (a (r i)))
    (B := fun i => radWeight (b (r i))) (fun y v => (ha y v).comp ht)
    (fun y v => (hb y v).comp ht) F hρ
  refine ⟨K,hK,r ∘ u,w,?_,?_,?_⟩
  · rw [radBoth_mix _ _ _ hw]
    exact (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hr (u i)).1 (hw i))).trans (by rw [← Finset.sum_mul,h₁,one_mul])
  · rw [radBoth_mix _ _ _ hw]
    exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hr (u i)).2 (hw i)))
  · intro y hy
    rw [radWeight_mix _ _ hw,radWeight_mix _ _ hw]
    exact ⟨(ht' y hy).1.le,(ht' y hy).2.le⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y p q : H →L[ℂ] H} {t : ℝ}

variable {a b : ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {δ : ℝ} {x : H}

omit [DecidableEq ι] in
theorem radCompress_small (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hp : RadSlice (radWeight a) t p)
    (hc : ∀ c ∈ R, Commute p c) (hb : ∀ i, b i ∈ R)
    (h₁ : ‖p x‖ ≤ 2*δ)
    (h₂ : ‖radWeight a x‖ ≤ t) (h₃ : ‖radWeight b x‖ ≤ t)
    (h : radBoth a b x ≤ δ) :
    radBoth a (radCompress a p) x ≤ (4+24*t)*δ := by
  have h₄ := radCompress_estimate hp (hc _ (radWeight_mem hb)) (fun i => hc _ (hb i))
    (fun i => hc _ (star_mem (hb i))) x
  linarith only [h,h₄,mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity),
    mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)]

omit [DecidableEq ι] in
theorem radCompress_scaled_small (hδ : 0 ≤ δ)
    (hp : RadSlice (radWeight a) t p)
    (hc : ∀ c ∈ R, Commute p c) (hb : ∀ i, b i ∈ R)
    (h₁ : ‖p x‖ ≤ 2*δ)
    (h₂ : ‖radWeight a x‖ ≤ t) (h₃ : ‖radWeight b x‖ ≤ t)
    (γ : ℂ) (h : radDist a (γ • b) x ≤ δ) :
    radDist a (radCompress a p) x ≤ (4+(8*‖γ‖^2+4)*t)*δ := by
  have h₄ := radCompress_scaled hp (hc _ (radWeight_mem hb)) (fun i => hc _ (hb i)) x γ
  have ha := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  have hb' := mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)
  linarith only [h,h₄,ha,mul_le_mul_of_nonneg_left hb' (sq_nonneg ‖γ‖)]

omit [DecidableEq ι] [Fintype ι] in
theorem radSlice_near (ht : 2 ≤ t) (hY : ‖Y‖ ≤ t/2)
    (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ F : Finset H, ∀ X p : H →L[ℂ] H, RadSlice X t p → star X = X →
      (∀ v ∈ F, ‖X v - Y v‖ ≤ δ) → ‖p x‖ ≤ 2*δ ∧ ‖X x‖ ≤ t := by
  obtain ⟨F,_,hF⟩ := radSlice_tests ht hY x hδ
  refine ⟨F,?_⟩
  intro X p hp hs h
  obtain ⟨h₁,h₂⟩ := hF X p hp hs h
  rw [hx,mul_one] at h₂
  exact ⟨h₁,by linarith only [h₂,hδ',ht]⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {a b : ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}

omit [DecidableEq ι] in
theorem radDist_near (a b : ι → H →L[ℂ] H) (z y : H) :
    radDist a b z ≤ 2*radDist a b y +
      4*((∑ i, ‖a i (z-y)‖^2)+(∑ i, ‖b i (z-y)‖^2)) := by
  unfold radDist
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : (a i-b i) z = (a i-b i) y + (a i (z-y) + -(b i (z-y))) := by
    simp only [sub_apply,map_sub]
    abel
  have hh := radTwo (a i (z-y)) (-(b i (z-y)))
  rw [norm_neg] at hh
  rw [he]
  exact (radTwo _ _).trans (by linarith only [hh])

omit [DecidableEq ι] in
theorem radBoth_near (a b : ι → H →L[ℂ] H) (z y : H) :
    radBoth a b z ≤ 2*radBoth a b y +
      4*(qv (radWeight a) (z-y)+qv (radWeight b) (z-y)) := by
  have h₁ := radDist_near a b z y
  have h₂ := radDist_near (star a) (star b) z y
  simp only [Pi.star_apply] at h₂
  unfold radBoth
  rw [radWeight_qv,radWeight_qv]
  linarith only [h₁,h₂]

theorem radCompress_approx {t δ : ℝ} (ht : 0 ≤ t) (hd : δ ≤ 1)
    {x z : H} {Y p v : H →L[ℂ] H} (hv : ∀ c ∈ R, Commute v c)
    (ha : ∀ i, a i ∈ R) (hp : RadSlice (radWeight a) t p) (hpr : p ∈ R)
    (hY : ‖Y‖ ≤ t/2) (hz : ‖z-v x‖ ≤ 1)
    (he : ‖radWeight a (z-v x)-Y (z-v x)‖ ≤ δ) :
    radBoth a (radCompress a p) z ≤
      2 * (‖v‖^2 * radBoth a (radCompress a p) x) + 4*(1+3*t)*‖z-v x‖ := by
  let y := z - v x
  have hy : ‖y‖ ≤ 1 := hz
  have h₁ : ‖Y y‖ ≤ t := (Y.le_opNorm y).trans ((mul_le_of_le_one_right
    (norm_nonneg _) hy).trans (by linarith only [hY,ht]))
  have h₂ : ‖radWeight a y‖ ≤ 1+t := by
    change ‖radWeight a y-Y y‖ ≤ δ at he
    linarith only [norm_sub_norm_le (radWeight a y) (Y y),he,hd,h₁]
  have h₃ : qv (radWeight a) y ≤ ‖y‖*(1+t) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
  have h₄ : ‖radWeight (radCompress a p)‖ ≤ 2*t :=
    (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (radCompress_col ht hp) (radCompress_row ht hp))
  have h₅ : qv (radWeight (radCompress a p)) y ≤ 2*t*‖y‖ :=
    (le_abs_self _).trans ((qv_abs _ _).trans (mul_le_mul h₄
      (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hy)
      (sq_nonneg _) (by positivity)))
  have h₆ := radBoth_intertwine hv ha (radCompress_mem ha hpr) x
  apply (radBoth_near a (radCompress a p) z (v x)).trans
  change 2 * _ + 4*(qv _ y + qv _ y) ≤ 2 * _ + 4*(1+3*t)*‖y‖
  linarith only [h₃,h₅,h₆]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {x z : H} {S : Set (H →L[ℂ] H)}

theorem StableVec.radOrbit (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ v ∈ commutantAlgebra R, ∃ w ∈ R, ‖z-v x‖ ≤ ρ ∧ ‖z-w x‖ ≤ ρ := by
  intro R
  obtain ⟨e,he',es,ei,ex,ed⟩ := pairGram_support (commutantAlgebra R) x
  have he : e ∈ R := pairGram_double he'
  obtain ⟨f,hf,fs,fi,fx,fd⟩ := pairGram_support R x
  obtain ⟨ez,fz⟩ := pairGram_supported hz he es ei ex hf fs fi fx
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp ((ed _).mp ez) ρ hρ
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp ((fd _).mp fz) ρ hρ
  rw [dist_eq_norm] at hv hw
  exact ⟨v.val,v.property,w.val,w.property,hv.le,hw.le⟩

theorem radBudget {θ η t : ℝ} (hθ : 0 < θ) (hη : 0 < η) (ht : 0 ≤ t)
    (u v : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4*(2*(4+24*t)+1)*δ ≤ η ∧
      2*(u^2*((4+24*t)*δ)) ≤ θ/2 ∧ 2*(v^2*((4+24*t)*δ)) ≤ θ/2 := by
  let C := 4+24*t
  have hC : 0 < C := by unfold C; positivity
  let A := 4*(2*C+1)
  let B := 4*(u^2+v^2+1)*C
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let δ := min 1 (min (η/A) (θ/B))
  have hd : 0 < δ := by unfold δ; positivity
  have ha : δ*A ≤ η := (le_div_iff₀ hA).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hb : δ*B ≤ θ := (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,hd,min_le_left _ _,by rwa [mul_comm],?_⟩
  change 2 * (u^2 * (C*δ)) ≤ θ/2 ∧ 2 * (v^2 * (C*δ)) ≤ θ/2
  unfold B at hb
  constructor <;> linarith only [hb,show 0 ≤ δ*C by positivity,
    show 0 ≤ δ*C*u^2 by positivity,show 0 ≤ δ*C*v^2 by positivity]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {a b : ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {x z : H} {Y p v : H →L[ℂ] H} {P : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {θ δ ρ t : ℝ}

theorem radCompress_compare (ht : 0 ≤ t) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hρ : ρ ≤ 1) (hr : 4*(1+3*t)*ρ ≤ θ/2)
    (hv : ∀ c ∈ R, Commute v c)
    (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ P)
    (hp : RadSlice (radWeight a) t p) (hpr : p ∈ R)
    (hc : ∀ c ∈ P, Commute p c)
    (hY : ‖Y‖ ≤ t/2) (hz : ‖z-v x‖ ≤ ρ)
    (he : ‖radWeight a (z-v x)-Y (z-v x)‖ ≤ δ)
    (h₁ : ‖p x‖ ≤ 2*δ)
    (h₂ : ‖radWeight a x‖ ≤ t) (h₃ : ‖radWeight b x‖ ≤ t)
    (h : radBoth a b x ≤ δ) (hu : 2*(‖v‖^2*((4+24*t)*δ)) ≤ θ/2) :
    radBoth a (radCompress a p) x ≤ (4+24*t)*δ ∧
    radBoth a (radCompress a p) z ≤ θ := by
  have h₄ := radCompress_small hd ht hp hc hb h₁ h₂ h₃ h
  refine ⟨h₄,?_⟩
  apply (radCompress_approx ht hd' hv ha hp hpr hY (hz.trans hρ) he).trans
  have h₅ : 2 * (‖v‖^2 * radBoth a (radCompress a p) x) ≤ θ/2 := by
    apply le_trans _ hu
    gcongr
  have h₆ : 4*(1+3*t)*‖z-v x‖ ≤ θ/2 :=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans hr
  linarith only [h₅,h₆]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uJ

variable {x z : H} {S : Set (H →L[ℂ] H)} {t ε : ℝ}

set_option maxHeartbeats 800000 in
theorem StableVec.radLocal
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) (ht : 2 ≤ t) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ X Y : H →L[ℂ] H, ‖X‖ ≤ t/2 → ‖Y‖ ≤ t/2 →
      ∃ F : Finset H, ∀ (J : Type uJ) [Fintype J] [DecidableEq J]
        (a b : J → H →L[ℂ] H), (∀ i, a i ∈ R) → (∀ i, b i ∈ commutantAlgebra R) →
        (∀ y ∈ F, ‖radWeight a y-X y‖ ≤ δ ∧ ‖radWeight b y-Y y‖ ≤ δ) →
        radBoth a b x ≤ δ → radBoth a b z < ε := by
  classical
  intro R
  let P := commutantAlgebra R
  let θ := ε/16
  have hθ : 0 < θ := by unfold θ; positivity
  have ht' : 0 ≤ t := by linarith only [ht]
  obtain ⟨η,hη,hcol⟩ := hz.paired_columns hx t hθ
  let ρ := min 1 ((θ/2)/(4*(1+3*t)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : 4*(1+3*t)*ρ ≤ θ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨v,hv,w,hw,hv',hw'⟩ := hz.radOrbit hρ
  obtain ⟨δ,hd,hd',hd₁,hd₂,hd₃⟩ := radBudget hθ hη ht' ‖v‖ ‖w‖
  refine ⟨δ,hd,?_⟩
  intro X Y hX hY
  obtain ⟨F,hF⟩ := radSlice_near ht hX hx hd hd'
  obtain ⟨G,hG⟩ := radSlice_near ht hY hx hd hd'
  let E := insert (z-v x) (insert (z-w x) (F ∪ G))
  refine ⟨E,?_⟩
  intro J _ _ a b ha hb he h
  obtain ⟨p,hp⟩ := radSlice_exists (radWeight_star a) t
  obtain ⟨q,hq⟩ := radSlice_exists (radWeight_star b) t
  have hpR : p ∈ R := hp.mem (radWeight_mem ha)
  have hqP : q ∈ P := hq.mem (radWeight_mem hb)
  obtain ⟨h₁,h₂⟩ := hF _ p hp (radWeight_star a)
    (fun y hy => (he y (by simp [E,hy])).1)
  obtain ⟨h₃,h₄⟩ := hG _ q hq (radWeight_star b)
    (fun y hy => (he y (by simp [E,hy])).2)
  obtain ⟨ax,az⟩ := radCompress_compare ht' hd.le hd' (min_le_left _ _) hr
    (commutant_iff.mp hv) ha hb hp hpR
    (fun _ hc => (commutant_iff.mp hc _ hpR).symm) hX hv'
    (he _ (by simp [E])).1 h₁ h₂ h₄ h hd₂
  obtain ⟨bx,bz⟩ := radCompress_compare ht' hd.le hd' (min_le_left _ _) hr
    (v := w) (fun _ hc => (commutant_iff.mp hc _ hw).symm) hb ha hq hqP
    (commutant_iff.mp hqP) hY hw' (he _ (by simp [E])).2 h₃ h₄ h₂
    (by rwa [radBoth_flip]) hd₃
  have hc : radBoth (radCompress a p) (radCompress b q) x ≤ η := by
    rw [radBoth_flip a] at ax
    exact (radBoth_triangle _ a b _ x).trans (by linarith only [ax,bx,h,hd₁])
  have hc' : radBoth (radCompress a p) (radCompress b q) z < θ :=
    hcol J _ _ (radCompress_mem ha hpR) (radCompress_mem hb hqP)
      (radCompress_col ht' hp) (radCompress_row ht' hp)
      (radCompress_col ht' hq) (radCompress_row ht' hq) hc
  rw [radBoth_flip b] at bz
  apply (radBoth_triangle _ (radCompress a p) (radCompress b q) _ z).trans_lt
  unfold θ at az bz hc'
  linarith only [az,bz,hc',hε]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uJ

variable {x z : H} {S : Set (H →L[ℂ] H)} {t ε : ℝ}

universe uF

/-- Uniform transfer with a bound only on the weak limits of the sums of the
column and row squares. Neither orbit is required to contain the vector. -/
theorem StableVec.radWeak
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) (ht : 2 ≤ t) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (α : Type uF) (l : Filter α)
      (a b : α → J → H →L[ℂ] H), (∀ n j, a n j ∈ R) →
      (∀ n j, b n j ∈ commutantAlgebra R) →
      ∀ X Y : H →L[ℂ] H, ‖X‖ ≤ t/2 → ‖Y‖ ≤ t/2 →
      (∀ y v, Tendsto (fun n => ⟪v,radWeight (a n) y⟫_ℂ) l (𝓝 ⟪v,X y⟫_ℂ)) →
      (∀ y v, Tendsto (fun n => ⟪v,radWeight (b n) y⟫_ℂ) l (𝓝 ⟪v,Y y⟫_ℂ)) →
      ∀ᶠ n in l, radBoth (a n) (b n) x ≤ δ → radBoth (a n) (b n) z < ε := by
  classical
  intro R
  obtain ⟨δ,hd,hu⟩ := hz.radLocal hx ht hε
  refine ⟨δ,hd,?_⟩
  intro J _ α l a b ha hb X Y hX hY ha' hb'
  obtain ⟨F,hF⟩ := hu X Y hX hY
  by_contra h
  have hf : ∃ᶠ n in l, radBoth (a n) (b n) x ≤ δ ∧ ε ≤ radBoth (a n) (b n) z := by
    change ¬∀ᶠ n in l, ¬(radBoth (a n) (b n) x ≤ δ ∧ ε ≤ radBoth (a n) (b n) z)
    simpa only [not_and,not_le] using h
  obtain ⟨K,hK,u,w,h₁,h₂,h₃⟩ := radWeak_counter ha' hb' hf F hd
  exact h₂.not_gt (hF (K × J) _ _ (radMix_mem ha u w) (radMix_mem hb u w) h₃ h₁)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α : Type*} {l : Filter α} {a : α → ι → H →L[ℂ] H}
  {A B : H →L[ℂ] H} {C : ℝ}

omit [DecidableEq ι] in
theorem radWeak_weight
    (ha : ∀ y v, Tendsto (fun n => ⟪v,(∑ j, star (a n j)*a n j) y⟫_ℂ) l (𝓝 ⟪v,A y⟫_ℂ))
    (hb : ∀ y v, Tendsto (fun n => ⟪v,(∑ j, a n j*star (a n j)) y⟫_ℂ) l (𝓝 ⟪v,B y⟫_ℂ))
    (y v : H) :
    Tendsto (fun n => ⟪v,radWeight (a n) y⟫_ℂ) l (𝓝 ⟪v,(A+B) y⟫_ℂ) := by
  simpa only [radWeight,add_apply,inner_add_right] using (ha y v).add (hb y v)

omit [DecidableEq ι] in
theorem radWeak_sum {a : α → ι → H →L[ℂ] H} {A : ι → H →L[ℂ] H}
    (ha : ∀ j y v, Tendsto (fun n => ⟪v,a n j y⟫_ℂ) l (𝓝 ⟪v,A j y⟫_ℂ))
    (y v : H) :
    Tendsto (fun n => ⟪v,(∑ j, a n j) y⟫_ℂ) l (𝓝 ⟪v,(∑ j, A j) y⟫_ℂ) := by
  simpa only [sum_apply,inner_sum] using tendsto_finsetSum Finset.univ (fun j _ => ha j y v)

theorem radWeak_size (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖A+B‖ ≤ (2 + 4*|C|)/2 := by
  linarith only [hA,hB,norm_add_le A B,le_abs_self C]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uJ

variable {x z : H} {S : Set (H →L[ℂ] H)} {t ε : ℝ}

universe uF

/-- The weak-operator version of `StableVec.paired_columns`. Only the four
limit operators have to satisfy the common bound, uniformly over column length. -/
theorem StableVec.weak_paired_columns
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (α : Type uF) (l : Filter α)
      (a b : α → J → H →L[ℂ] H), (∀ n j, a n j ∈ R) →
      (∀ n j, b n j ∈ commutantAlgebra R) →
      ∀ A B D E : H →L[ℂ] H, ‖A‖ ≤ C → ‖B‖ ≤ C → ‖D‖ ≤ C → ‖E‖ ≤ C →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ j, star (a n j)*a n j) y⟫_ℂ) l (𝓝 ⟪v,A y⟫_ℂ)) →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ j, a n j*star (a n j)) y⟫_ℂ) l (𝓝 ⟪v,B y⟫_ℂ)) →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ j, star (b n j)*b n j) y⟫_ℂ) l (𝓝 ⟪v,D y⟫_ℂ)) →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ j, b n j*star (b n j)) y⟫_ℂ) l (𝓝 ⟪v,E y⟫_ℂ)) →
      ∀ᶠ n in l, (∑ j, ‖(a n j-b n j) x‖^2) +
                   (∑ j, ‖(star (a n j)-star (b n j)) x‖^2) ≤ δ →
                 (∑ j, ‖(a n j-b n j) z‖^2) +
                   (∑ j, ‖(star (a n j)-star (b n j)) z‖^2) < ε := by
  intro R
  obtain ⟨δ,hd,h⟩ := hz.radWeak hx (show 2 ≤ 2+4*|C| from le_add_of_nonneg_right (by positivity)) hε
  refine ⟨δ,hd,?_⟩
  intro J _ α l a b ha hb A B D E hA hB hD hE h₁ h₂ h₃ h₄
  exact h J α l a b ha hb _ _ (radWeak_size hA hB) (radWeak_size hD hE)
    (radWeak_weight h₁ h₂) (radWeak_weight h₃ h₄)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uJ

variable {x z : H} {S : Set (H →L[ℂ] H)} {t ε : ℝ}

universe uF

/-- Per-coordinate square limits, with scalar limits for the tested errors.
The tolerance is independent of the number of entries and the indexing filter. -/
theorem StableVec.weak_column_limits
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (α : Type uF) (l : Filter α) [l.NeBot]
      (a b : α → J → H →L[ℂ] H), (∀ n j, a n j ∈ R) →
      (∀ n j, b n j ∈ commutantAlgebra R) →
      ∀ A B D E : J → H →L[ℂ] H,
      ‖∑ j, A j‖ ≤ C → ‖∑ j, B j‖ ≤ C → ‖∑ j, D j‖ ≤ C → ‖∑ j, E j‖ ≤ C →
      (∀ j y v, Tendsto (fun n => ⟪v,(star (a n j)*a n j) y⟫_ℂ) l (𝓝 ⟪v,A j y⟫_ℂ)) →
      (∀ j y v, Tendsto (fun n => ⟪v,(a n j*star (a n j)) y⟫_ℂ) l (𝓝 ⟪v,B j y⟫_ℂ)) →
      (∀ j y v, Tendsto (fun n => ⟪v,(star (b n j)*b n j) y⟫_ℂ) l (𝓝 ⟪v,D j y⟫_ℂ)) →
      (∀ j y v, Tendsto (fun n => ⟪v,(b n j*star (b n j)) y⟫_ℂ) l (𝓝 ⟪v,E j y⟫_ℂ)) →
      ∀ d e : ℝ, Tendsto (fun n => radBoth (a n) (b n) x) l (𝓝 d) →
        Tendsto (fun n => radBoth (a n) (b n) z) l (𝓝 e) → d ≤ δ → e < ε := by
  intro R
  obtain ⟨δ,hd,h⟩ := hz.weak_paired_columns hx C (half_pos hε)
  refine ⟨δ/2,half_pos hd,?_⟩
  intro J _ α l _ a b ha hb A B D E hA hB hD hE h₁ h₂ h₃ h₄ d e hdx hez hle
  have h' : ∀ᶠ n in l, radBoth (a n) (b n) x ≤ δ → radBoth (a n) (b n) z < ε/2 :=
    h J α l a b ha hb _ _ _ _ hA hB hD hE (radWeak_sum h₁) (radWeak_sum h₂)
      (radWeak_sum h₃) (radWeak_sum h₄)
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto hez
  filter_upwards [h',hdx.eventually_lt tendsto_const_nhds
    (hle.trans_lt (half_lt_self hd))] with n hn hm
  exact (hn hm.le).le
end PureSW
end
