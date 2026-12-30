import SWStart.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Linarith

/-! Compactness and Baire arguments in §§2–4 that do not depend on a particular representation. -/
noncomputable section
open Set Metric TopologicalSpace Filter
open scoped Topology
namespace PureSW
section Compactness
variable {X : Type*} [TopologicalSpace X]

/-- Lemma 2.2. If an open set contains the intersection of decreasing compact sets, it contains one of them. -/
theorem nested_inside (K : ℕ → Set X) (hdec : Antitone K) (hc : IsCompact (K 0))
    (hcl : ∀ n, IsClosed (K n)) {U : Set X} (hu : IsOpen U) (hi : (⋂ n, K n) ⊆ U) :
    ∃ n, K n ⊆ U := by
  by_contra h
  have hne (n : ℕ) : (K n ∩ Uᶜ).Nonempty := by
    by_contra hn
    apply h
    exact ⟨n, fun x hx => Classical.byContradiction fun hu' => hn ⟨x,hx,hu'⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K n ∩ Uᶜ) (fun n => fun _ hx => ⟨hdec (Nat.le_succ n) hx.1, hx.2⟩)
    hne (hc.inter_right hu.isClosed_compl) (fun n => (hcl n).inter hu.isClosed_compl)
  exact (mem_iInter.mp hx 0).2 (hi (mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)))

/-- Uniform approximation in Lemma 2.2 for neighborhoods detected by continuous maps. -/
theorem compact_lock {Y : Type*} [TopologicalSpace Y] (K : ℕ → Set X)
    (hdec : Antitone K) (hc : IsCompact (K 0)) (hcl : ∀ n, IsClosed (K n))
    (p : X) (huniq : ∀ x, (∀ n, x ∈ K n) → x = p)
    (f : X → Y) (hf : ContinuousAt f p) {V : Set Y} (hV : V ∈ 𝓝 (f p)) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ K n, f x ∈ V := by
  obtain ⟨U, hsub, huo, hp⟩ := mem_nhds_iff.mp (hf.preimage_mem_nhds hV)
  have hi : (⋂ n, K n) ⊆ U := fun x hx => (huniq x (mem_iInter.mp hx)).symm ▸ hp
  obtain ⟨N,hN⟩ := nested_inside K hdec hc hcl huo hi
  exact ⟨N,fun n hn x hx => hsub (hN (hdec hn hx))⟩

/-- Step 2 of Proposition 4.2. The strict bound on the restriction norm at a finite stage. -/
theorem eventually_small_on_nested (K : ℕ → Set X) (hdec : Antitone K)
    (hc : IsCompact (K 0)) (hcl : ∀ n, IsClosed (K n))
    (g : X → ℂ) (hg : Continuous g) (ε : ℝ)
    (h : ∀ x ∈ ⋂ n, K n, ‖g x‖ < ε) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ K n, ‖g x‖ < ε := by
  obtain ⟨N,hN⟩ := nested_inside K hdec hc hcl
    (isOpen_lt hg.norm (continuous_const (y := ε))) (fun x hx => h x hx)
  exact ⟨N,fun n hn x hx => hN (hdec hn hx)⟩
end Compactness

section Continuity
variable {X H Y : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [SeparableSpace Y] [Nonempty Y]

omit [Nonempty X] in
/-- Lemma 3.1. A countable family of maps has a dense set of common continuity points. -/
theorem dense_common_continuity {ι : Type*} [Countable ι] (f : ι → X → Y)
    (hf : ∀ i y r, 0 < r → IsClosed (f i ⁻¹' closedBall y r)) :
    Dense {x | ∀ i, ContinuousAt (f i) x} := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)
  let F (p : ι × ℕ) (n : ℕ) := f p.1 ⁻¹' closedBall (denseSeq Y n) (r p.2)
  let U (p : ι × ℕ) := ⋃ n, interior (F p n)
  have hu (p) : IsOpen (U p) := isOpen_iUnion fun _ => isOpen_interior
  have hd (p) : Dense (U p) := by
    apply dense_iUnion_interior_of_closed (fun n => hf p.1 (denseSeq Y n) _ (hr p.2))
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := (denseRange_denseSeq Y).exists_dist_lt (f p.1 x) (hr p.2)
    exact mem_iUnion.mpr ⟨n, mem_closedBall.mpr hn.le⟩
  apply (dense_iInter_of_isOpen hu hd).mono
  intro x hx i
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hx (i,k))
  have hxn : dist (f i x) (denseSeq Y n) ≤ r k := mem_closedBall.mp (show x ∈ F (i,k) n from interior_subset hn)
  filter_upwards [isOpen_interior.mem_nhds hn] with z hz
  have hzn : dist (f i z) (denseSeq Y n) ≤ r k := mem_closedBall.mp (show z ∈ F (i,k) n from interior_subset hz)
  change r k < ε / 2 at hk
  refine lt_of_le_of_lt (dist_triangle_right _ _ (denseSeq Y n)) ?_
  linarith

/-- Pass from continuity on a countable dense family of vectors to continuity on all vectors. -/
theorem common_vector_continuity [NormedAddCommGroup H] [SeparableSpace H]
    (f : H → X → Y) (hf : ∀ v y r, 0 < r → IsClosed (f v ⁻¹' closedBall y r))
    (hbound : ∀ v w x, dist (f v x) (f w x) ≤ (‖v‖ + ‖w‖) * ‖v-w‖) :
    ∃ x, ∀ v, ContinuousAt (f v) x := by
  obtain ⟨x, hx⟩ := (dense_common_continuity
    (fun n => f (denseSeq H n)) (fun n => hf _)).nonempty
  refine ⟨x,fun v => Metric.continuousAt_iff'.mpr ?_⟩
  intro ε hε
  have h3 : 0 < ε / 3 := by linarith
  have hc : Continuous (fun w : H => (‖v‖ + ‖w‖) * ‖v-w‖) :=
    (continuous_const.add continuous_id.norm).mul (continuous_const.sub continuous_id).norm
  have hm : v ∈ {w : H | (‖v‖ + ‖w‖) * ‖v-w‖ < ε / 3} := by
    simpa using h3
  obtain ⟨w,hw,hn⟩ := mem_closure_iff.mp (denseRange_denseSeq H v)
    _ (isOpen_lt hc continuous_const) hm
  obtain ⟨i,rfl⟩ := hn
  have hh : (‖v‖ + ‖denseSeq H i‖) * ‖v-denseSeq H i‖ < ε / 3 := hw
  filter_upwards [Metric.continuousAt_iff'.mp (hx i) _ h3] with z hz
  refine lt_of_le_of_lt (dist_triangle4 (f v z) (f (denseSeq H i) z)
    (f (denseSeq H i) x) (f v x)) ?_
  rw [dist_comm (f (denseSeq H i) x) (f v x)]
  linarith [hbound v (denseSeq H i) z, hbound v (denseSeq H i) x]

omit [BaireSpace X] [Nonempty X] [SeparableSpace Y] [Nonempty Y] in
/-- Lemma 3.4. Two sequences approaching the same continuity point cannot have uniformly separated images. -/
theorem no_separated_limits {x : X} {f : X → Y} (hc : ContinuousAt f x)
    {a b : ℕ → X} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hsep : ∀ n, 1 < dist (f (a n)) (f (b n))) : False := by
  have h := (hc.tendsto.comp ha).dist (hc.tendsto.comp hb)
  rw [dist_self] at h
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto h (Eventually.of_forall fun n => (hsep n).le)
  exact not_le.mpr zero_lt_one hle
end Continuity

end PureSW
end

/-! Step 3 of Proposition 4.2. Represent normal functionals in a subspace of the continuous dual.
    This lemma takes openness, density and a concrete realization of the commutant as inputs. -/
noncomputable section
open TopologicalSpace Set
namespace PureSW
variable {R X : Type*} [CStarAlgebra R] [TopologicalSpace X] [BaireSpace X] [Nonempty X]

def testNorm (C : X → Submodule ℂ R) (g : R →L[ℂ] ℂ) (x : X) : ℝ :=
  ‖g.comp (C x).subtypeL‖

/-- A countable dense family of test functionals vanishing at the identity detects a scalar commutant.
    Here P models the predual of R and C x models the commutant of representation x. -/
theorem exists_scalar_commutant (P : Submodule ℂ (R →L[ℂ] ℂ)) [SeparableSpace P]
    (hsep : ∀ y z : R, (∀ g ∈ P, g y = g z) → y = z)
    (φ : R →L[ℂ] ℂ) (hφ : φ ∈ P) (hu : φ 1 = 1)
    (C : X → Submodule ℂ R)
    (ho : ∀ g ∈ P, g 1 = 0 → ∀ ε : ℝ, 0 < ε → IsOpen {x | testNorm C g x < ε})
    (hd : ∀ g ∈ P, g 1 = 0 → ∀ ε : ℝ, 0 < ε → Dense {x | testNorm C g x < ε}) :
    ∃ x : X, ∀ y ∈ C x, y = φ y • (1 : R) := by
  let J : Set P := {g | g.val 1 = 0}
  let _ : SeparableSpace J := (IsSeparable.of_separableSpace J).separableSpace
  let _ : Nonempty J := ⟨⟨0,rfl⟩⟩
  let g (i : ℕ) := (denseSeq J i).val.val
  have hg (i : ℕ) : g i ∈ P := (denseSeq J i).val.property
  have hz (i : ℕ) : g i 1 = 0 := (denseSeq J i).property
  obtain ⟨x, hx⟩ := exists_common_zero (fun i => testNorm C (g i))
    (fun i z => norm_nonneg ((g i).comp (C z).subtypeL)) (fun i => ho _ (hg i) (hz i)) (fun i => hd _ (hg i) (hz i))
  refine ⟨x, ?_⟩
  intro y hy
  have hzall : ∀ f : J, f.val.val y = 0 := by
    have hc : Continuous (fun f : J => f.val.val y) :=
      (ContinuousLinearMap.apply ℂ ℂ y).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hcl := isClosed_eq hc (continuous_const (y := (0 : ℂ)))
    intro f
    apply closure_minimal (s := range (denseSeq J)) _ hcl (denseRange_denseSeq J f)
    rintro _ ⟨i, rfl⟩
    have h0 : ‖(g i).comp (C x).subtypeL‖ = 0 := hx i
    have hl := ((g i).comp (C x).subtypeL).le_opNorm (⟨y,hy⟩ : C x)
    rw [h0, zero_mul] at hl
    exact norm_le_zero_iff.mp hl
  apply hsep
  intro f hf
  have hf' : f - f 1 • φ ∈ P := P.sub_mem hf (P.smul_mem _ hφ)
  have h1 : (f - f 1 • φ) 1 = 0 := by
    change f 1 - f 1 * φ 1 = 0
    rw [hu,mul_one,sub_self]
  have he : (f - f 1 • φ) y = 0 := hzall ⟨⟨_,hf'⟩,h1⟩
  change f y - f 1 * φ y = 0 at he
  rw [map_smul, smul_eq_mul, mul_comm]
  exact sub_eq_zero.mp he

omit [BaireSpace X] [Nonempty X] in
/-- Lemma 3.1. Uniformly separated images of two dense orbits rule out any continuity point. -/
theorem no_gap_at_continuity {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {p : X} (hp : ContinuousAt f p) {S T : Set X}
    (hs : Dense S) (ht : Dense T)
    (hgap : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ dist (f s) (f t)) : False := by
  have h := Metric.continuousAt_iff'.mp hp 1 zero_lt_one
  obtain ⟨s,hs',hsp⟩ := mem_closure_iff_nhds.mp (hs p) _ h
  obtain ⟨t,ht',htp⟩ := mem_closure_iff_nhds.mp (ht p) _ h
  have hlt : dist (f s) (f t) < 1 + 1 :=
    lt_of_le_of_lt (dist_triangle_right _ _ (f p)) (add_lt_add hs' ht')
  exact (not_lt_of_ge (hgap s hsp t htp)) (by simpa only [one_add_one_eq_two] using hlt)

end PureSW
end