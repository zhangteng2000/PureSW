import SWStart.CentralCompression
import SWStart.CopiesFull

/-! From families of central projections to a sequence of disjoint representations with the same restriction. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def CentralSupply (B : StarSubalgebra ℂ A) (σ : Rep A H) : Prop :=
  ∀ m : ℕ, ∃ π : Rep A H, ExtendsOn B σ π ∧
    ∃ p : Fin m → H →L[ℂ] H, (∀ i, CenterOf π (p i)) ∧
      (∀ i, star (p i) = p i) ∧ (∀ i, p i*p i = p i) ∧
      (∀ i, p i ≠ 0) ∧ (∀ i j, i ≠ j → p i*p j = 0)

theorem disjoint_of_central [SeparableSpace H] (B : StarSubalgebra ℂ A) {σ : Rep A H}
    (hf : FactorImage (B.map σ)) (hs : CentralSupply B σ) :
    DisjointSupply B (copiesRep σ) := by
  intro m
  obtain ⟨π,he,p,hp,hsa,hid,hn,ho⟩ := hs m
  have hc (i : Fin m) : ∀ a ∈ B.map σ, Commute (p i) a := by
    rintro _ ⟨b,hb,rfl⟩
    change Commute (p i) (σ b)
    rw [← he b hb]
    exact (hp i).1 b
  choose v hv hr hvc using fun i => copies_full hf (hc i) (hsa i) (hid i) (hn i)
  have hz (i) : CenterOf (copiesRep π) (v i*star (v i)) := by
    rw [hr]
    exact repeat_center (hp i)
  refine ⟨fun i => cutRep (copiesRep π) (v i) (hv i) (hz i).1,?_,?_⟩
  · intro i b hb
    change star (v i)*repeatOp (π b)*v i = repeatOp (σ b)
    have hh : Commute (v i) (repeatOp (σ b)) := hvc i _ ⟨b,hb,rfl⟩
    rw [he b hb,mul_assoc,← hh.eq,← mul_assoc,hv,one_mul]
  · intro i j hij
    apply cuts_disjoint (hv i) (hv j) (hz i) (hz j)
    rw [hr,hr]
    change diagonalEmbed H (p i)*diagonalEmbed H (p j) = 0
    rw [← map_mul,ho i j hij,map_zero]

end PureSW
end