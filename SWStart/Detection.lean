import SWStart.FullSupport

/-! Choose a countable family in the commutant of a factor so that a fixed nonzero projection detects every nonzero vector after some member acts on it. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p : H →L[ℂ] H}

def commutantAlgebra (C : StarSubalgebra ℂ (H →L[ℂ] H)) :=
  StarSubalgebra.centralizer ℂ (C : Set (H →L[ℂ] H))

theorem commutant_iff {T : H →L[ℂ] H} :
    T ∈ commutantAlgebra C ↔ ∀ a ∈ C, Commute T a := by
  rw [commutantAlgebra,StarSubalgebra.mem_centralizer_iff]
  constructor
  · exact fun ht a ha => (ht a ha).1.symm
  · intro ht a ha
    exact ⟨(ht a ha).symm,(ht (star a) (star_mem (show a ∈ C from ha))).symm⟩

theorem commutant_factor (hf : FactorImage C) : FactorImage (commutantAlgebra C) := by
  intro T ht hd
  apply hf T
  · intro a ha
    exact (hd a (fun b hb => ((commutant_iff.mp hb) a ha).symm)).symm
  · exact fun b hb => (ht _ (commutant_iff.mpr hb)).symm

theorem detects (hf : FactorImage C) (hc : ∀ a ∈ C, Commute p a)
    (hs : star p = p) (hn : p ≠ 0) (x : H)
    (h : ∀ T ∈ commutantAlgebra C, p (T x) = 0) : x = 0 := by
  let R := (innerSL ℂ x).smulRight x
  have hp : DoubleCommutes (commutantAlgebra C) p :=
    fun _ hz => hz _ (commutant_iff.mpr hc)
  have he : R = 0 := by
    apply full_support (commutant_factor hf) hp hn
    intro a ha
    apply ContinuousLinearMap.ext
    intro v
    change ⟪x,a (p v)⟫_ℂ • x = 0
    have hh := h (star a) (star_mem ha)
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,
      hs,hh,inner_zero_left,zero_smul]
  have hr : ⟪x,x⟫_ℂ • x = 0 := DFunLike.congr_fun he x
  rcases smul_eq_zero.mp hr with hx|hx
  · exact inner_self_eq_zero.mp hx
  · exact hx

theorem countable_detection [SeparableSpace H] (hf : FactorImage C)
    (hc : ∀ a ∈ C, Commute p a) (hs : star p = p) (hi : p*p = p) (hn : p ≠ 0) :
    ∃ T : ℕ → H →L[ℂ] H, (∀ i, ∀ a ∈ C, Commute (T i) a) ∧ (∀ i, p*T i = T i) ∧
      ∀ x, (∀ i, T i x = 0) → x = 0 := by
  let D := commutantAlgebra C
  let U (t : D) := {x : H | p (t.val x) ≠ 0}
  have ho (t : D) : IsOpen (U t) :=
    (isClosed_eq (p.continuous.comp t.val.continuous) continuous_const).isOpen_compl
  obtain ⟨s,hc',hu⟩ := isOpen_iUnion_countable U ho
  obtain ⟨t,ht⟩ := (hc'.insert (0 : D)).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun i => p*(t i).val,fun i a ha =>
    (hc a ha).mul_left ((commutant_iff.mp (t i).property) _ ha),?_,?_⟩
  · intro i
    rw [← mul_assoc,hi]
  · intro x hx
    apply detects hf hc hs hn x
    intro R hR
    by_contra h
    have hx' : x ∈ ⋃ z, U z := mem_iUnion.mpr ⟨⟨R,hR⟩,h⟩
    rw [← hu] at hx'
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx'
    obtain ⟨i,rfl⟩ := (show z ∈ range t from by rw [← ht]; exact mem_insert_of_mem _ hz)
    exact hxz (hx i)

end PureSW
end