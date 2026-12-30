import SWStart.Strict
import Mathlib.Order.Zorn

/-! Use Zorn's lemma to choose a maximal commuting family of projections. On a separable space it suffices to check countably many projections. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def ReducingFamily (π : Rep A H) (F : Set (H →L[ℂ] H)) : Prop :=
  ∀ p ∈ F, star p = p ∧ p*p = p ∧ (∀ a, Commute p (π a)) ∧ ∀ q ∈ F, Commute p q

theorem maximal_projections (π : Rep A H) :
    ∃ F : Set (H →L[ℂ] H), F.Nonempty ∧ ReducingFamily π F ∧
      ∀ p, star p = p → p*p = p → (∀ a, Commute p (π a)) →
        (∀ q ∈ F, Commute p q) → p ∈ F := by
  let M := {F | ReducingFamily π F}
  have hup (c : Set (Set (H →L[ℂ] H))) (h : c ⊆ M) (hc : IsChain (· ⊆ ·) c) :
      ∃ F ∈ M, ∀ D ∈ c, D ⊆ F := by
    refine ⟨⋃₀ c,?_,fun D hD => subset_sUnion_of_mem hD⟩
    intro p hp
    obtain ⟨D,hD,hd⟩ := mem_sUnion.mp hp
    obtain ⟨a,b,d,_⟩ := h hD p hd
    refine ⟨a,b,d,?_⟩
    intro q hq
    obtain ⟨E,hE,he⟩ := mem_sUnion.mp hq
    obtain ⟨L,hL,h1,h2⟩ := hc.directedOn D hD E hE
    exact (h hL p (h1 hd)).2.2.2 q (h2 he)
  obtain ⟨F,hF,hmax⟩ := zorn_subset M hup
  have add (p : H →L[ℂ] H) (hs : star p = p) (hi : p*p = p)
      (hr : ∀ a, Commute p (π a)) (hc : ∀ q ∈ F, Commute p q) : p ∈ F := by
    have h : insert p F ∈ M := by
      rintro t (rfl|ht)
      · refine ⟨hs,hi,hr,?_⟩
        rintro q (rfl|hq)
        · exact Commute.refl _
        · exact hc q hq
      · obtain ⟨a,b,d,e⟩ := hF t ht
        refine ⟨a,b,d,?_⟩
        rintro q (rfl|hq)
        · exact (hc _ ht).symm
        · exact e q hq
    exact hmax h (subset_insert _ _) (mem_insert _ _)
  exact ⟨F,⟨0,add 0 (star_zero _) (zero_mul _) (fun _ => Commute.zero_left _)
    (fun _ _ => Commute.zero_left _)⟩,hF,add⟩

theorem countable_projections [SeparableSpace H] {F : Set (H →L[ℂ] H)}
    (hne : F.Nonempty) (hs : ∀ p ∈ F, star p = p) :
    ∃ q : ℕ → H →L[ℂ] H, (∀ n, q n ∈ F) ∧
      ∀ T : H →L[ℂ] H, (∀ n, Commute T (q n)) → ∀ p ∈ F, Commute T p := by
  let f (p : F) (i : ℕ) := p.val (denseSeq H i)
  let D := range f
  let _ : Nonempty F := hne.to_subtype
  let _ : Nonempty D := (range_nonempty f).to_subtype
  choose q hq using fun i => (denseSeq D i).property
  refine ⟨fun i => (q i).val,fun i => (q i).property,?_⟩
  intro T ht p hp
  have eq (x y : H) : ⟪T (p x),y⟫_ℂ = ⟪T x,p y⟫_ℂ := by
    apply ((denseRange_denseSeq H).prodMap (denseRange_denseSeq H)).induction_on
      (p := fun v => ⟪T (p v.1),v.2⟫_ℂ = ⟪T v.1,p v.2⟫_ℂ) (x,y)
      (isClosed_eq ((T.continuous.comp (p.continuous.comp continuous_fst)).inner continuous_snd)
        ((T.continuous.comp continuous_fst).inner (p.continuous.comp continuous_snd)))
    rintro ⟨i,j⟩
    let r : D := ⟨f ⟨p,hp⟩,mem_range_self _⟩
    apply (denseRange_denseSeq D).induction_on r
      (p := fun v => ⟪T (v.val i),denseSeq H j⟫_ℂ = ⟪T (denseSeq H i),v.val j⟫_ℂ)
      (isClosed_eq ((T.continuous.comp ((continuous_apply _).comp continuous_subtype_val)).inner
        continuous_const) (continuous_const.inner ((continuous_apply _).comp continuous_subtype_val)))
    intro n
    rw [← hq n]
    have he : T ((q n).val (denseSeq H i)) = (q n).val (T (denseSeq H i)) :=
      DFunLike.congr_fun (ht n).eq _
    change ⟪T ((q n).val (denseSeq H i)),denseSeq H j⟫_ℂ =
      ⟪T (denseSeq H i),(q n).val (denseSeq H j)⟫_ℂ
    rw [he,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      hs _ (q n).property]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪T (p x),y⟫_ℂ = ⟪p (T x),y⟫_ℂ
  conv => rhs; rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hs p hp]
  exact eq x y

end PureSW
end