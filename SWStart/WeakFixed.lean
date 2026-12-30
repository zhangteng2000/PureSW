import Mathlib.Topology.Baire.LocallyCompactRegular
import SWStart.MinimalSet
import SWStart.Radius

/-! The fixed point principle in the first step of Lemma 3.2 uses only weak-star compactness, norm separability, and an isometric action. -/
noncomputable section
open Set TopologicalSpace Metric
namespace PureSW
variable {A I : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem weak_fixed (T : I → WeakDual ℂ A → WeakDual ℂ A) (ht : ∀ i, Continuous (T i))
    (hid : ∃ i, ∀ x, T i x = x) (hm : ∀ i k, ∃ l, ∀ x, T l x = T i (T k x))
    (hv : ∀ i, ∃ k, ∀ x, T k (T i x) = x ∧ T i (T k x) = x)
    (hd : ∀ i x y, dist (T i x).toStrongDual (T i y).toStrongDual =
      dist x.toStrongDual y.toStrongDual)
    (C : Set (WeakDual ℂ A)) (hc : IsCompact C) (hn : C.Nonempty)
    (hi : StableSet T C) (hc' : Convex ℝ C)
    (hsep : IsSeparable (WeakDual.toStrongDual '' C))
    (hb : Bornology.IsBounded (WeakDual.toStrongDual '' C)) :
    ∃ x ∈ C, ∀ i, T i x = x := by
  let j := (WeakDual.toStrongDual : WeakDual ℂ A → StrongDual ℂ A)
  have hs (F : Set (Set (WeakDual ℂ A))) (hf : ∀ S ∈ F, Convex ℝ S) :
      Convex ℝ (⋂₀ F) := by
    intro x hx y hy a b ha hb he
    exact mem_sInter.mpr fun S h =>
      hf _ h (mem_sInter.mp hx S h) (mem_sInter.mp hy S h) ha hb he
  obtain ⟨D,hD,hnD,hcD,hiD,hvD,hminD⟩ :=
    minimal_compact T C (Convex ℝ) hs hc hn hi hc'
  obtain ⟨K,hK,hnK,hcK,hiK,_,hminK⟩ :=
    minimal_compact T D (fun _ => True) (by simp) hcD hnD hiD trivial
  have hsub := image_mono (f := j) (hK.trans hD)
  let S := j '' K
  have hbS : Bornology.IsBounded S := hb.subset hsub
  by_cases h : S.Nontrivial
  · exfalso
    let d := diam S
    have hp : 0 < d := diam_pos h hbS
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcK
    let _ : Nonempty K := hnK.to_subtype
    let _ : SeparableSpace S := (hsep.mono hsub).separableSpace
    let f : K → S := fun x => ⟨j x,mem_image_of_mem j x.property⟩
    let _ : Nonempty S := ⟨f (Classical.arbitrary K)⟩
    have hcl (_ : Unit) (y : S) (r : ℝ) (_hr : 0 < r) :
        IsClosed (f ⁻¹' closedBall y r) :=
      (WeakDual.isCompact_closedBall y.val r).isClosed.preimage continuous_subtype_val
    obtain ⟨p,hp'⟩ := (dense_common_continuity (fun _ : Unit => f) hcl).nonempty
    have hct' := (show Continuous (fun y : S => y.val) from continuous_subtype_val).continuousAt.comp
      (hp' ())
    have hct : ContinuousAt (fun x : K => j x) p := hct'
    obtain ⟨F,v,hv',hF⟩ := minimal_cover j T ht hid hm
      (fun i => (hv i).imp (fun _ h x => (h x).1)) hd K hcK hiK
      (fun L hL h1 h2 h3 => hminK L hL h1 h2 h3 trivial) p hct (half_pos hp)
    have hmid : MidClosed j D := by
      intro x hx y hy
      exact ⟨_,hvD hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num),rfl⟩
    have hdiam (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist (j x) (j y) ≤ d :=
      dist_le_diam_of_mem hbS (mem_image_of_mem j hx) (mem_image_of_mem j hy)
    obtain ⟨z,hz,r,hr,hrd,hzr⟩ := smaller_radius j D K hmid hK hnK hp hdiam F v hv' hF
    let L := D ∩ ⋂ x ∈ K, j ⁻¹' closedBall (j x) r
    have hL : IsCompact L := hcD.inter_right (isClosed_iInter fun x => isClosed_iInter
      fun _ => (WeakDual.isCompact_closedBall (j x) r).isClosed)
    have hiL : StableSet T L := by
      intro i x hx
      obtain ⟨k,hk⟩ := hv i
      refine ⟨hiD i hx.1,mem_iInter₂.mpr fun y hy => ?_⟩
      change dist (j (T i x)) (j y) ≤ r
      rw [← (hk y).2,show dist (j (T i x)) (j (T i (T k y))) = _ from hd i x (T k y)]
      exact mem_iInter₂.mp hx.2 (T k y) (hiK k hy)
    have hvL : Convex ℝ L := by
      intro x hx y hy a b ha hb he
      refine ⟨hvD hx.1 hy.1 ha hb he,mem_iInter₂.mpr fun w hw => ?_⟩
      exact (convex_closedBall (j w) r)
        (show j x ∈ closedBall (j w) r from mem_iInter₂.mp hx.2 w hw)
        (show j y ∈ closedBall (j w) r from mem_iInter₂.mp hy.2 w hw) ha hb he
    have hDL := hminD L inter_subset_left
      ⟨z,hz,mem_iInter₂.mpr (fun x hx => show j z ∈ closedBall (j x) r from hzr x hx)⟩ hL hiL hvL
    apply (not_le.mpr hrd)
    apply diam_le_of_forall_dist_le hr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact mem_iInter₂.mp (hDL (hK hx)).2 y hy
  · obtain ⟨x,hx⟩ := hnK
    refine ⟨x,hD (hK hx),fun i => ?_⟩
    apply WeakDual.toStrongDual.injective
    by_contra hne
    exact h ⟨_,mem_image_of_mem j (hiK i hx),_,mem_image_of_mem j hx,hne⟩

end PureSW
end