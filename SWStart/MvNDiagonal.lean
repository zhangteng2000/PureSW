import SWStart.MvNTrace
import SWStart.MvNInfinite
import SWStart.CentralLimit

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_masa_through (hr : MvNProj C r) :
    ∃ D : StarSubalgebra ℂ (H →L[ℂ] H), D ≤ commutantAlgebra C ∧ r ∈ D ∧
      (∀ d ∈ D, ∀ e ∈ D, Commute d e) ∧
      (∀ p ∈ commutantAlgebra C, (∀ d ∈ D, Commute p d) → p ∈ D) := by
  let R := commutantAlgebra C ⊓ StarSubalgebra.centralizer ℂ {r}
  have memR (d) : d ∈ R ↔ d ∈ commutantAlgebra C ∧ Commute d r := by
    refine ⟨fun h => ⟨h.1,((StarSubalgebra.mem_centralizer_iff ℂ).mp h.2 r (mem_singleton _)).1.symm⟩,?_⟩
    rintro ⟨hd,he⟩
    refine ⟨hd,(StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    rintro a (rfl : a=r)
    rw [hr.sa]
    exact ⟨he.eq.symm,he.eq.symm⟩
  have hj : JointCuts R 0 ∅ := by simp [JointCuts]
  obtain ⟨F,hf,hm⟩ := maximal_cuts hj (by
    intro d _ _ _ _ a _
    simp)
  have hrF : r ∈ F := hm r ((memR r).mpr ⟨hr.mem,Commute.refl _⟩) hr.sa hr.sq
    (fun d hd => ((memR _).mp (hf d hd).1).2.symm)
  let S := (C : Set (H →L[ℂ] H)) ∪ F
  have hs : ∀ T ∈ S, star T ∈ S := by
    rintro T (h|h)
    · exact Or.inl (star_mem h)
    · rw [(hf T h).2.1]
      exact Or.inr h
  let D := StarSubalgebra.centralizer ℂ S
  have hD (T) : T ∈ D ↔ ∀ a ∈ S, Commute T a := by
    rw [show D = _ from rfl, StarSubalgebra.mem_centralizer_iff]
    exact ⟨fun h a ha => (h a ha).1.symm, fun h a ha => ⟨(h a ha).symm,(h _ (hs a ha)).symm⟩⟩
  have hFD (T) (h : T ∈ F) : T ∈ D := by
    apply (hD T).mpr
    rintro a (ha|ha)
    · exact commutant_iff.mp ((memR _).mp (hf T h).1).1 _ ha
    · exact (hf T h).2.2.2.2 _ ha
  have hF (p) (hp : star p = p) (hi : p*p = p) (hc : ∀ a ∈ S, Commute p a) : p ∈ F :=
    hm p ((memR _).mpr ⟨commutant_iff.mpr (fun _ h => hc _ (Or.inl h)),hc r (Or.inr hrF)⟩)
      hp hi (fun _ h => hc _ (Or.inr h))
  refine ⟨D,fun {T} ht => commutant_iff.mpr (fun _ ha => (hD T).mp ht _ (Or.inl ha)),
    hFD r hrF,?_,?_⟩
  · intro d hd e he
    exact commute_of_projections S hs (fun p hp hi hc =>
      (hD d).mp hd _ (Or.inr (hF _ hp hi hc))) _ ((hD e).mp he)
  · intro p hp hc
    apply (hD p).mpr
    rintro a (ha|ha)
    · exact commutant_iff.mp hp _ ha
    · exact hc _ (hFD a ha)

theorem mvn_finite_diagonal [SeparableSpace H] (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r) (hne : r≠0) :
    NormalDiagonal (commutantAlgebra C) := by
  obtain ⟨y,hy,_,hc⟩ := mvn_corner_fixed hf hr hfin hne
  obtain ⟨D,hD,hrD,hab,hm⟩ := mvn_masa_through hr
  exact ⟨D,hD,hab,hm,y,hy,fun d hd a ha => hc a ha d (hD hd) (hab d hd r hrD)⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

/-- Every nonzero projection dominates the mutually orthogonal range projections of a sequence of isometries. -/
def MvNInfiniteSupply (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ p ∈ R, star p=p → p*p=p → p≠0 →
    ∃ U : ℕ → H →L[ℂ] H, (∀ i, U i ∈ R) ∧
      (∀ i, star (U i)*U i=1) ∧ (∀ i, p*U i=U i) ∧
      ∀ i j, i≠j → star (U i)*U j=0

theorem mvn_diagonal_or_infinite [SeparableSpace H]
    (hf : FactorImage (commutantAlgebra C)) :
    NormalDiagonal (commutantAlgebra C) ∨ MvNInfiniteSupply (commutantAlgebra C) := by
  by_cases h : ∃ q, MvNProj C q ∧ q≠0 ∧ MvNFinite C q
  · obtain ⟨q,hq,hne,hfin⟩ := h
    exact Or.inl (mvn_finite_diagonal hf hq hfin hne)
  · push Not at h
    exact Or.inr (fun _ hp hs hi he => mvn_infinite_copies hf h ⟨hp,hs,hi⟩ he)

universe u

theorem mvn_normal_diagonal_step
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (D : StarSubalgebra ℂ (K →L[ℂ] K)),
      FactorImage (commutantAlgebra D) → SeparatingUnit (commutantAlgebra D) →
        MvNInfiniteSupply (commutantAlgebra D) → NormalDiagonal (commutantAlgebra D)) :
    NormalDiagonalStep.{u} := by
  intro K _ _ _ _ D hf hs
  exact (mvn_diagonal_or_infinite hf).elim id (h K D hf hs)

end PureSW
end
