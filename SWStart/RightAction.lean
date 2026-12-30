import SWStart.Quotient
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.Linarith

/-! A countable dense family for the right unitary action in Step 1 of Lemma 5.1. -/
noncomputable section
open Set TopologicalSpace Metric Filter
open scoped Topology
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

def rightAction (B : StarSubalgebra ℂ A) (u : unitary B) : Q B →ₗ[ℂ] Q B :=
  (subspace B).mapQ (subspace B) ((LinearMap.mul ℂ A).flip u.val.val)
    (by intro x hx; exact B.mul_mem (show x ∈ B from hx) u.val.property)

@[simp] theorem rightAction_mk (B : StarSubalgebra ℂ A) (u : unitary B) (x : A) :
    rightAction B u ((subspace B).mkQ x) = (subspace B).mkQ (x * u.val.val) := rfl

theorem rightAction_inverse (B : StarSubalgebra ℂ A) (u : unitary B) (z : Q B) :
    rightAction B (star u) (rightAction B u z) = z := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (subspace B) z
  have h : u.val.val * star u.val.val = 1 :=
    congrArg (fun t : B => (t : A)) u.property.2
  change (subspace B).mkQ (x*u.val.val * star u.val.val) = (subspace B).mkQ x
  rw [mul_assoc, h, mul_one]

theorem rightAction_norm (B : StarSubalgebra ℂ A) (u : unitary B) (z : Q B) :
    ‖rightAction B u z‖ = ‖z‖ := by
  let f := fun x : A => x * u.val.val
  have hu : u.val.val ∈ unitary A :=
    ⟨congrArg (fun t : B => (t : A)) u.property.1,
     congrArg (fun t : B => (t : A)) u.property.2⟩
  have hi : Isometry f := Isometry.of_dist_eq fun x y => by
    dsimp [f]
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_mem_unitary _ hu]
  have him : f '' (subspace B : Set A) = (subspace B : Set A) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact B.mul_mem (show y ∈ B from hy) u.val.property
    · intro hx
      have hs : star u.val.val ∈ B := star_mem u.val.property
      exact ⟨x * star u.val.val, B.mul_mem (show x ∈ B from hx) hs,
        by dsimp [f]; rw [mul_assoc, hu.1, mul_one]⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (subspace B) z
  change ‖(subspace B).mkQ (f x)‖ = ‖(subspace B).mkQ x‖
  rw [quotient_norm_eq_infDist, quotient_norm_eq_infDist]
  have hh := infDist_image (x := x) (t := (subspace B : Set A)) hi
  rw [him] at hh
  exact hh

theorem rightAction_dist (B : StarSubalgebra ℂ A) (u : unitary B) (x y : Q B) :
    dist (rightAction B u x) (rightAction B u y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, rightAction_norm, dist_eq_norm]

/-- A family of isometries on a separable metric space has a countable pointwise dense subfamily. -/
theorem countable_family_pointwise {E I : Type*} [MetricSpace E] [SeparableSpace E]
    [Nonempty E] [Nonempty I] (F : I → E → E) (hiso : ∀ i x y, dist (F i x) (F i y) = dist x y) :
    ∃ D : Set I, D.Countable ∧ ∀ i : I, ∃ r : ℕ → I, (∀ n, r n ∈ D) ∧
      ∀ x, Tendsto (fun n => F (r n) x) atTop (𝓝 (F i x)) := by
  let g : I → ℕ → E := fun i n => F i (denseSeq E n)
  have hsep : SeparableSpace (Set.range g) :=
    (IsSeparable.of_separableSpace (Set.range g)).separableSpace
  let _ : SeparableSpace (Set.range g) := hsep
  obtain ⟨S, hsc, hsg, hds⟩ := exists_countable_dense_subset (Set.range g)
  have hr (s : S) : ∃ j : I, g j = s.val := hsg s.property
  choose pick hpick using hr
  let _ : Countable S := hsc.to_subtype
  refine ⟨Set.range pick, countable_range _, fun i => ?_⟩
  obtain ⟨ys, hys, ht⟩ := mem_closure_iff_seq_limit.mp (hds (mem_range_self i))
  let r : ℕ → I := fun n => pick ⟨ys n, hys n⟩
  refine ⟨r, fun n => ⟨_, rfl⟩, fun x => ?_⟩
  have ht' : Tendsto (fun n => g (r n)) atTop (𝓝 (g i)) :=
    ht.congr' (Eventually.of_forall fun n => (hpick ⟨ys n, hys n⟩).symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε / 3 := by linarith
  obtain ⟨j, hj⟩ := (denseRange_denseSeq E).exists_dist_lt x h3
  have hlim := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ht' j) _ h3
  filter_upwards [hlim] with n hn
  change dist (F (r n) (denseSeq E j)) (F i (denseSeq E j)) < ε / 3 at hn
  refine lt_of_le_of_lt (dist_triangle4 (F (r n) x) (F (r n) (denseSeq E j))
    (F i (denseSeq E j)) (F i x)) ?_
  rw [hiso, hiso i, dist_comm (denseSeq E j) x]
  linarith

def DenseRightFamily (B : StarSubalgebra ℂ A) (D : Set (unitary B)) : Prop :=
  ∀ u : unitary B, ∃ r : ℕ → unitary B, (∀ n, r n ∈ D) ∧
    ∀ x : A, Tendsto (fun n => ‖(subspace B).mkQ (x * (r n).val.val - x * u.val.val)‖)
      atTop (𝓝 0)

theorem countable_right_family (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
    (hq : SeparableSpace (Q B)) :
    ∃ D : Set (unitary B), D.Countable ∧ DenseRightFamily B D := by
  let _ : IsClosed (subspace B : Set A) := hB
  let _ : SeparableSpace (Q B) := hq
  obtain ⟨D,hd,hf⟩ := countable_family_pointwise
    (fun u : unitary B => (rightAction B u : Q B → Q B)) (rightAction_dist B)
  refine ⟨D,hd, fun u => ?_⟩
  obtain ⟨r,hr,ht⟩ := hf u
  refine ⟨r,hr, fun x => ?_⟩
  simp only [map_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mp (ht ((subspace B).mkQ x))

end PureSW
end