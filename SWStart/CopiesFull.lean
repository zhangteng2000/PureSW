import SWStart.Detection
import SWStart.Stack
import SWStart.SlotShift

/-! Every nonzero projection in the commutant of a factor becomes equivalent to the identity in the commutant of the countably amplified restriction. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def diagonalEmbed (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Rep (H →L[ℂ] H) (Copies H) := copiesRep (StarAlgHom.id ℂ _)

set_option maxHeartbeats 750000 in
theorem copies_full [SeparableSpace H] {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hf : FactorImage C) {p : H →L[ℂ] H} (hc : ∀ a ∈ C, Commute p a)
    (hs : star p = p) (hi : p*p = p) (hn : p ≠ 0) :
    ∃ v : Copies H →L[ℂ] Copies H, star v*v = 1 ∧ v*star v = repeatOp p ∧
      ∀ a ∈ C, Commute v (repeatOp a) := by
  obtain ⟨t,hc',hr,ht⟩ := countable_detection hf hc hs hi hn
  let δ := diagonalEmbed H
  let D := C.map δ
  have hshift : ShiftModel δ := copies_shift_model (StarAlgHom.id ℂ (H →L[ℂ] H))
  obtain ⟨u,w,h,_,hu,hw⟩ := hshift.pair
  let v := fun i : ℕ => w^i*u
  have hv (i : ℕ) : star (v i)*v i = 1 := by
    unfold v
    rw [star_mul,mul_assoc,← mul_assoc (star (w^i)),iso_power h.right,one_mul,h.left]
  have hv' (i : ℕ) (a : H →L[ℂ] H) : Commute (v i) (δ a) := by
    exact ((hw a).pow_left i).mul_left (hu a)
  have hb (i : ℕ) : δ p*(v i*δ (t i)) = v i*δ (t i) := by
    rw [← mul_assoc,← (hv' i p).eq,mul_assoc,← map_mul,hr]
  have hb' (i : ℕ) (a) (ha : a ∈ D) : Commute (v i*δ (t i)) a := by
    obtain ⟨b,hb,rfl⟩ := ha
    exact (hv' i b).mul_left ((hc' i b hb).map δ)
  have hj (x : Copies H) (hx : ∀ i, δ (t i) x = 0) : x = 0 := by
    apply lp.ext
    funext j
    apply ht (x j)
    intro i
    exact congrArg (fun y : Copies H => y j) (hx i)
  obtain ⟨T,hT,hp,hcT⟩ := stack_injection (C := D) (v := v)
    (t := fun i => δ (t i)) (p := δ p) hv (shift_orth h) hb hb' hj
  obtain ⟨s,his,hrs,hcs⟩ := polar_injection hT hp hcT
  have hss : star (δ p) = δ p := by rw [← map_star,hs]
  have hii : δ p * δ p = δ p := by rw [← map_mul,hi]
  obtain ⟨b,hb,hb',hbc⟩ := absorb_projection his hss hii hrs
  refine ⟨b,hb,hb',?_⟩
  intro a ha
  change Commute b (δ a)
  apply hbc
  · exact ((hc a ha).map δ).symm
  · exact (hcs _ ⟨a,ha,rfl⟩).symm
  · rw [← map_star]
    exact ((hc _ (star_mem ha)).map δ).symm
  · exact (hcs _ (star_mem (show δ a ∈ D from ⟨a,ha,rfl⟩))).symm

end PureSW
end