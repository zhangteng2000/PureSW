import SWStart.Category
import SWStart.States

/-! Given a finite cover by balls of radii strictly below the diameter, iterated midpoints yield a uniform smaller radius. -/
noncomputable section
open Set Metric
namespace PureSW
variable {X Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def MidClosed (j : X → Y) (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ z ∈ C, j z = (1/2 : ℝ) • j x + (1/2 : ℝ) • j y

theorem mid_dist (x y z : Y) :
    dist ((1/2 : ℝ) • x + (1/2 : ℝ) • y) z ≤ (dist x z + dist y z) / 2 := by
  have he : (1/2 : ℝ) • x + (1/2 : ℝ) • y - z =
      (1/2 : ℝ) • (x-z) + (1/2 : ℝ) • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul]
    norm_num
  rw [dist_eq_norm,he,dist_eq_norm x,dist_eq_norm y]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact le_of_eq (by ring)

theorem smaller_radius (j : X → Y) (C K : Set X) (hm : MidClosed j C)
    (hs : K ⊆ C) (hn : K.Nonempty) {d : ℝ} (hp : 0 < d)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist (j x) (j y) ≤ d)
    (F : Finset I) (v : I → X) (hv : ∀ i, v i ∈ K)
    (hf : ∀ x ∈ K, ∃ i ∈ F, dist (j x) (j (v i)) < d/2) :
    ∃ z ∈ C, ∃ r : ℝ, 0 ≤ r ∧ r < d ∧ ∀ x ∈ K, dist (j z) (j x) ≤ r := by
  classical
  have aux (G : Finset I) :
      ∃ z ∈ C, ∃ r : ℝ, 0 ≤ r ∧ r < d ∧ (∀ x ∈ K, dist (j z) (j x) ≤ d) ∧
      ∀ x ∈ K, (∃ i ∈ G, dist (j x) (j (v i)) < d/2) → dist (j z) (j x) ≤ r := by
    induction G using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,hs hx,0,le_rfl,hp,hd x hx,by simp⟩
    | @insert i G _ ih =>
      obtain ⟨y,hy,r,hr,hrd,hy1,hy2⟩ := ih
      obtain ⟨z,hz,he⟩ := hm y hy (v i) (hs (hv i))
      refine ⟨z,hz,(d+max r (d/2))/2,by positivity,?_,?_,?_⟩
      · linarith [max_lt hrd (show d/2 < d by linarith)]
      · intro x hx
        rw [he]
        exact (mid_dist ..).trans (by linarith [hy1 x hx,hd (v i) (hv i) x hx])
      · rintro x hx ⟨k,hk,hkx⟩
        rw [he]
        apply (mid_dist ..).trans
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [dist_comm] at hkx
          linarith [hy1 x hx,le_max_right r (d/2)]
        · linarith [hy2 x hx ⟨k,hk,hkx⟩,hd (v i) (hv i) x hx,le_max_left r (d/2)]
  obtain ⟨z,hz,r,hr,hr',_,hh⟩ := aux F
  exact ⟨z,hz,r,hr,hr',fun x hx => hh x hx (hf x hx)⟩
end PureSW
end