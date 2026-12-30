import SWStart.Absorb

/-! Dilate any finite decomposition by projections to one in which every block is equivalent to the identity.
    The first isometry intertwines the original decomposition with the new one. -/
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ} {P Q : Fin m → H →L[ℂ] H} {u v : H →L[ℂ] H}

def padCut (u v : H →L[ℂ] H) (P Q : Fin m → H →L[ℂ] H) (i : Fin m) :=
  u * P i * star u + v * Q i * star v

theorem pad_left (h : SplitPair u v) (P Q : Fin m → H →L[ℂ] H) (i : Fin m) :
    padCut u v P Q i * u = u * P i := by
  rw [padCut,add_mul,mul_assoc _ (star u),h.left,mul_one,mul_assoc _ (star v),
    split_rev h,mul_zero,add_zero]

theorem pad_right (h : SplitPair u v) (P Q : Fin m → H →L[ℂ] H) (i : Fin m) :
    padCut u v P Q i * v = v * Q i := by
  rw [padCut,add_mul,mul_assoc _ (star v),h.right,mul_one,mul_assoc _ (star u),
    h.orth,mul_zero,zero_add]

theorem pad_partition (h : SplitPair u v) (hp : Partition P) (hq : Partition Q) :
    Partition (padCut u v P Q) := by
  constructor
  · intro i
    simp only [padCut,star_add,star_mul,star_star,hp.self,hq.self,mul_assoc]
  · intro i
    apply split_cancel h
    · rw [mul_assoc,pad_left h,← mul_assoc,pad_left h,mul_assoc,hp.square]
    · rw [mul_assoc,pad_right h,← mul_assoc,pad_right h,mul_assoc,hq.square]
  · intro i j hij
    apply split_cancel h
    · rw [mul_assoc,pad_left h,← mul_assoc,pad_left h,mul_assoc,hp.orth _ _ hij,mul_zero,zero_mul]
    · rw [mul_assoc,pad_right h,← mul_assoc,pad_right h,mul_assoc,hq.orth _ _ hij,mul_zero,zero_mul]
  · apply split_cancel h
    · rw [Finset.sum_mul]
      simp only [pad_left h,← Finset.mul_sum,hp.total,mul_one,one_mul]
    · rw [Finset.sum_mul]
      simp only [pad_right h,← Finset.mul_sum,hq.total,mul_one,one_mul]

theorem iso_of_ranges {t : Fin m → H →L[ℂ] H} (hp : Partition P)
    (hi : ∀ i, star (t i)*t i = 1) (hr : ∀ i, t i * star (t i) = P i) : IsoPartition t := by
  refine ⟨hi,?_,by simp only [hr,hp.total]⟩
  intro i j hij
  have he := hp.orth i j hij
  rw [← hr,← hr] at he
  have hc := congrArg (fun x => star (t i) * x * t j) he
  change star (t i) * (t i * star (t i) * (t j * star (t j))) * t j =
    star (t i)*0*t j at hc
  rwa [← mul_assoc (star (t i)),← mul_assoc (star (t i)),hi,one_mul,
    mul_assoc (star (t i)),mul_assoc (t j),hi,
    mul_one,mul_zero,zero_mul] at hc

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (ρ : Rep A H)

theorem pad_full (h : SplitPair u v) (hp : Partition P)
    (hc : ∀ i, ∀ b ∈ B, Commute (P i) (ρ b))
    (hu : ∀ a, Commute u (ρ a)) (hv : ∀ a, Commute v (ρ a))
    {w : Fin m → H →L[ℂ] H} (hw : IsoPartition w)
    (hwc : ∀ i a, Commute (w i) (ρ a)) :
    ∃ R : Fin m → H →L[ℂ] H, Partition R ∧ FullPartition B ρ (range R) ∧
      ∀ i, R i*u = u*P i := by
  let Q := fun i => w i*star (w i)
  let R := padCut u v P Q
  have hr : Partition R := pad_partition h hp (range_partition hw)
  have he (i : Fin m) : star (v*w i)*(v*w i) = 1 := by
    rw [star_mul,mul_assoc,← mul_assoc (star v),h.right,one_mul,hw.iso]
  have hri (i : Fin m) : R i*(v*w i) = v*w i := by
    unfold R
    rw [← mul_assoc,pad_right h,mul_assoc]
    unfold Q
    rw [mul_assoc (w i),hw.iso,mul_one]
  have hs {t : H →L[ℂ] H} (ht : ∀ a, Commute t (ρ a)) (a) : Commute (star t) (ρ a) := by
    have he := congrArg star (ht (star a)).eq
    rw [star_mul,star_mul,← map_star,star_star] at he
    exact he.symm
  have hrc (i : Fin m) (b) (hb : b ∈ B) : Commute (R i) (ρ b) :=
    (((hu b).mul_left (hc i b hb)).mul_left (hs hu b)).add_left
      (((hv b).mul_left ((hwc i b).mul_left (hs (hwc i) b))).mul_left (hs hv b))
  choose t ht htr htc using fun i =>
    absorb_projection (he i) (hr.self i) (hr.square i) (hri i)
  refine ⟨R,hr,⟨m,t,iso_of_ranges hr ht htr,?_,?_⟩,pad_left h P Q⟩
  · intro i b hb
    apply htc i
    · exact (hrc i b hb).symm
    · exact ((hv b).mul_left (hwc i b)).symm
    · rw [← map_star]
      exact (hrc i _ (star_mem hb)).symm
    · rw [← map_star]
      exact ((hv _).mul_left (hwc i _)).symm
  · simp only [htr]
    exact Submodule.subset_span

end PureSW
end