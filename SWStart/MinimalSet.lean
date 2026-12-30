import SWStart.Category
import SWStart.States

/-! Minimal compact invariant sets, with an optional convexity requirement. -/
noncomputable section
open Set TopologicalSpace Metric
namespace PureSW
variable {X I : Type*} [TopologicalSpace X] [T2Space X]

def StableSet (T : I → X → X) (C : Set X) : Prop :=
  ∀ i, MapsTo (T i) C C

theorem minimal_compact (T : I → X → X) (C : Set X) (P : Set X → Prop)
    (hp : ∀ F : Set (Set X), (∀ S ∈ F, P S) → P (⋂₀ F))
    (hc : IsCompact C) (hn : C.Nonempty) (hi : StableSet T C) (hv : P C) :
    ∃ K ⊆ C, K.Nonempty ∧ IsCompact K ∧ StableSet T K ∧ P K ∧
      ∀ L ⊆ K, L.Nonempty → IsCompact L → StableSet T L → P L → K ⊆ L := by
  let D := {K : Set X | K.Nonempty ∧ IsCompact K ∧ StableSet T K ∧ P K}
  have hC : C ∈ D := ⟨hn,hc,hi,hv⟩
  have hs (F : Set (Set X)) (hF : F ⊆ D) (hch : IsChain (· ⊆ ·) F) (hne : F.Nonempty) :
      ∃ K ∈ D, ∀ S ∈ F, K ⊆ S := by
    obtain ⟨L,hl⟩ := hne
    have hcl : IsClosed (⋂₀ F) := isClosed_sInter (fun S h => (hF h).2.1.isClosed)
    refine ⟨⋂₀ F,⟨?_,(hF hl).2.1.of_isClosed_subset hcl (sInter_subset_of_mem hl),?_,
      hp F (fun S h => (hF h).2.2.2)⟩, fun _ h => sInter_subset_of_mem h⟩
    · let _ : Nonempty F := ⟨⟨L,hl⟩⟩
      have hd : DirectedOn (· ⊇ ·) F := by
        intro x hx y hy
        by_cases h : x = y
        · exact ⟨x,hx,Subset.rfl,by rw [h]⟩
        rcases hch hx hy h with h' | h'
        · exact ⟨x,hx,Subset.rfl,h'⟩
        · exact ⟨y,hy,h',Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd
        (fun _ h => (hF h).1) (fun _ h => (hF h).2.1) (fun _ h => (hF h).2.1.isClosed)
    · intro i x hx
      exact mem_sInter.mpr fun S h => (hF h).2.2.1 i (mem_sInter.mp hx S h)
  obtain ⟨K,hK,hmin⟩ := zorn_superset_nonempty D hs C hC
  obtain ⟨hne,hc',hi',hv'⟩ := hmin.1
  exact ⟨K,hK,hne,hc',hi',hv',fun L hL h1 h2 h3 h4 => hmin.2 (show L ∈ D from ⟨h1,h2,h3,h4⟩) hL⟩
omit [T2Space X] in
/-- A minimal weakly compact invariant set with a point of norm continuity admits a finite cover by arbitrarily small norm balls. -/
theorem minimal_cover {Y : Type*} [MetricSpace Y] (j : X → Y)
    (T : I → X → X) (ht : ∀ i, Continuous (T i))
    (hid : ∃ i, ∀ x, T i x = x)
    (hm : ∀ i k, ∃ l, ∀ x, T l x = T i (T k x))
    (hv : ∀ i, ∃ k, ∀ x, T k (T i x) = x)
    (hd : ∀ i x y, dist (j (T i x)) (j (T i y)) = dist (j x) (j y))
    (K : Set X) (hc : IsCompact K) (hs : StableSet T K)
    (hmin : ∀ L ⊆ K, L.Nonempty → IsCompact L → StableSet T L → K ⊆ L)
    (p : K) (hp : ContinuousAt (fun x : K => j x) p)
    {r : ℝ} (hr : 0 < r) :
    ∃ (F : Finset I) (v : I → X), (∀ i, v i ∈ K) ∧
      ∀ x ∈ K, ∃ i ∈ F, dist (j x) (j (v i)) < r := by
  choose u hu using hv
  obtain ⟨V,hV,hvo,hpv⟩ := mem_nhds_iff.mp (Metric.continuousAt_iff'.mp hp r hr)
  obtain ⟨U,huo,he⟩ := isOpen_induced_iff.mp hvo
  subst V
  have hcov : K ⊆ ⋃ i, T i ⁻¹' U := by
    let L := K ∩ (⋃ i, T i ⁻¹' U)ᶜ
    intro x hx
    by_contra h
    have hL : StableSet T L := by
      intro i a ha
      refine ⟨hs i ha.1,?_⟩
      intro h'
      obtain ⟨k,hk⟩ := mem_iUnion.mp h'
      obtain ⟨l,hl⟩ := hm k i
      apply ha.2
      exact mem_iUnion.mpr ⟨l,show T l a ∈ U by rw [hl]; exact hk⟩
    have hh := hmin L inter_subset_left ⟨x,hx,h⟩
      (hc.inter_right (isOpen_iUnion (fun i => huo.preimage (ht i))).isClosed_compl) hL p.property
    obtain ⟨i,hi⟩ := hid
    exact hh.2 (mem_iUnion.mpr ⟨i,show T i p.val ∈ U by rw [hi]; exact hpv⟩)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover _ (fun i => huo.preimage (ht i)) hcov
  refine ⟨F,fun i => T (u i) p,fun i => hs _ p.property,?_⟩
  intro x hx
  obtain ⟨i,hi,hU⟩ := mem_iUnion₂.mp (hF hx)
  have h1 : dist (j (T i x)) (j p) < r := hV (show (⟨T i x,hs _ hx⟩ : K) ∈ _ from hU)
  rw [← hd (u i),hu] at h1
  exact ⟨i,hi,h1⟩

end PureSW
end