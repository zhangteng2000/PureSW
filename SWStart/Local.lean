import SWStart.Reduction
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Separability lemmas for Corollary 1.3. Small B S means that the image of S in A/B is separable.
    All products are formed in A. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A] {B : StarSubalgebra ℂ A}

abbrev qmap (B : StarSubalgebra ℂ A) : A →ₗ[ℂ] Q B := (subspace B).mkQ

def Small (B : StarSubalgebra ℂ A) (S : Set A) : Prop := IsSeparable (qmap B '' S)

def sumSet {E : Type*} [Add E] (S T : Set E) :=
  (fun p : E × E => p.1 + p.2) '' (S ×ˢ T)

def mulSet (S T : Set A) := (fun p : A × A => p.1 * p.2) '' (S ×ˢ T)

theorem separable_sumSet {E : Type*} [Add E] [TopologicalSpace E] [ContinuousAdd E]
    {S T : Set E} (hS : IsSeparable S) (hT : IsSeparable T) : IsSeparable (sumSet S T) :=
  (hS.prod hT).image continuous_add

variable {S T : Set A}

theorem Small.mono (h : Small B T) (hsub : S ⊆ T) : Small B S :=
  IsSeparable.mono h (image_mono hsub)

theorem Small.union (hs : Small B S) (ht : Small B T) : Small B (S ∪ T) := by
  unfold Small
  rw [image_union]
  exact IsSeparable.union hs ht

theorem Small.closure (hs : Small B S) : Small B (_root_.closure S) := by
  apply (IsSeparable.closure hs).mono
  rintro _ ⟨x,hx,rfl⟩
  exact closure_subset_preimage_closure_image (subspace B).continuous_mkQ hx

theorem small_subalgebra (B : StarSubalgebra ℂ A) : Small B (B : Set A) := by
  apply (Set.countable_singleton (0 : Q B)).isSeparable.mono
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero (subspace B)).mpr hx

theorem Small.add (hs : Small B S) (ht : Small B T) : Small B (sumSet S T) := by
  apply (separable_sumSet hs ht).mono
  rintro _ ⟨_,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,rfl⟩
  exact ⟨(qmap B x,qmap B y), ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩, (map_add (qmap B) x y).symm⟩

/-- Lift a countable dense subset of the quotient image using openness of the quotient map. -/
theorem Small.representatives (hs : Small B S) :
    ∃ D : Set A, D.Countable ∧ D ⊆ S ∧ S ⊆ _root_.closure (sumSet D (B : Set A)) := by
  let _ : SeparableSpace (qmap B '' S) := IsSeparable.separableSpace hs
  obtain ⟨d, hdc, hds, hcl⟩ := exists_countable_dense_subset (qmap B '' S)
  let _ : Countable d := hdc.to_subtype
  have hex (z : d) : ∃ x ∈ S, qmap B x = (z : Q B) := hds z.property
  choose r hr hrz using hex
  refine ⟨Set.range r, countable_range _, range_subset_iff.mpr hr, ?_⟩
  have hin : qmap B ⁻¹' d ⊆ sumSet (Set.range r) (B : Set A) := by
    intro x hx
    let z : d := ⟨qmap B x, hx⟩
    have hb : x - r z ∈ B := (Submodule.Quotient.eq (subspace B)).mp (hrz z).symm
    exact ⟨(r z, x - r z), ⟨⟨z, rfl⟩, hb⟩, by change r z + (x-r z) = x; rw [add_comm, sub_add_cancel]⟩
  intro x hx
  have hx' : x ∈ qmap B ⁻¹' _root_.closure d := hcl ⟨x, hx, rfl⟩
  exact closure_mono hin ((subspace B).isOpenMap_mkQ.preimage_closure_subset_closure_preimage hx')

theorem Small.star_image (hs : Small B S) : Small B (star '' S) := by
  obtain ⟨D, hd, _, hD⟩ := hs.representatives
  apply (hd.image (fun d => qmap B (star d))).isSeparable.closure.mono
  rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
  have hc : Continuous (fun a => qmap B (star a)) :=
    (subspace B).continuous_mkQ.comp continuous_star
  refine map_mem_closure (f := fun z : A => qmap B (star z)) (x := x) hc (hD hx) ?_
  rintro _ ⟨⟨d,b⟩,⟨hd',hb⟩,rfl⟩
  refine ⟨d, hd', ?_⟩
  change qmap B (star d) = qmap B (star (d + b))
  have hsb : star b ∈ B := star_mem (show b ∈ B from hb)
  have hz : qmap B (star b) = 0 :=
    (Submodule.Quotient.mk_eq_zero (subspace B)).mpr hsb
  rw [star_add, map_add, hz, add_zero]

/-- If S is stable under left and right multiplication by B, products of pairs in S remain small modulo B. -/
theorem Small.product (hs : Small B S)
    (hl : ∀ b ∈ B, ∀ x ∈ S, b*x ∈ S) (hr : ∀ x ∈ S, ∀ b ∈ B, x*b ∈ S) :
    Small B (mulSet S S) := by
  obtain ⟨D, hd, hds, hD⟩ := hs.representatives
  have hc : (mulSet D D).Countable := (hd.prod hd).image _
  have hsmall := separable_sumSet (hc.image (qmap B)).isSeparable (separable_sumSet hs hs)
  apply hsmall.closure.mono
  rintro _ ⟨_,⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,rfl⟩
  have hf : Continuous (fun p : A × A => qmap B (p.1 * p.2)) :=
    (subspace B).continuous_mkQ.comp continuous_mul
  let E := sumSet D (B : Set A)
  have hp : (x,y) ∈ _root_.closure (E ×ˢ E) := by
    rw [closure_prod_eq]
    exact ⟨hD hx,hD hy⟩
  refine map_mem_closure (f := fun p : A × A => qmap B (p.1 * p.2)) (x := (x,y)) hf hp ?_
  rintro ⟨_,_⟩ ⟨⟨⟨d,b⟩,⟨hd',hb⟩,rfl⟩,⟨⟨e,c⟩,⟨he,hc'⟩,rfl⟩⟩
  have hz : qmap B (b*c) = 0 :=
    (Submodule.Quotient.mk_eq_zero (subspace B)).mpr (B.mul_mem hb hc')
  refine ⟨(qmap B (d*e),qmap B (d*c)+qmap B (b*e)), ⟨?_,?_⟩, ?_⟩
  · exact ⟨_, ⟨(d,e),⟨hd',he⟩,rfl⟩, rfl⟩
  · exact ⟨(qmap B (d*c), qmap B (b*e)),
      ⟨⟨_, hr d (hds hd') c hc',rfl⟩, ⟨_, hl b hb e (hds he),rfl⟩⟩, rfl⟩
  · change qmap B (d*e) + (qmap B (d*c) + qmap B (b*e)) = qmap B ((d+b)*(e+c))
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, hz, add_zero, add_assoc]

/-- Use the complex linear span of the unitaries. -/
theorem small_right (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (a : A)
    (h : IsSeparable (rightOrbit B a)) :
    Small B (Set.range fun b : B => a * (b : A)) := by
  let f : B →ₗ[ℂ] Q B :=
    (qmap B).comp ((LinearMap.mul ℂ A a).comp (subspace B).subtype)
  have hf : IsSeparable (f '' (unitary B : Set B)) := by
    apply h.mono
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩
  apply (hf.span (R := ℂ)).mono
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  apply Submodule.image_span_subset_span f (unitary B : Set B)
  exact ⟨b, by rw [CStarAlgebra.span_unitary]; exact Submodule.mem_top, rfl⟩

def doubleSet (B : StarSubalgebra ℂ A) (a : A) : Set A :=
  {x | ∃ b c : B, x = (b : A) * a * (c : A)}

/-- Pass from the one-sided unitary orbit to the two-sided B-orbit modulo B. -/
theorem small_double (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] {a : A}
    (ha : IsSelfAdjoint a) (h : IsSeparable (rightOrbit B a)) :
    Small B (doubleSet B a) := by
  have hr := small_right B a h
  have hl : Small B (Set.range fun b : B => (b : A) * a) := by
    apply hr.star_image.mono
    rintro _ ⟨b,rfl⟩
    refine ⟨a * star (b : A), ⟨star b, rfl⟩, ?_⟩
    rw [star_mul, star_star, ha.star_eq]
  obtain ⟨D, hd, hds, hdcl⟩ := hl.representatives
  obtain ⟨E, he, _, hecl⟩ := hr.representatives
  have hd' (x : D) : ∃ b : B, (b : A) * a = (x : A) := hds x.property
  choose r hr' using hd'
  let _ : Countable D := hd.to_subtype
  let F := (fun p : D × A => qmap B ((r p.1 : A) * p.2)) '' (Set.univ ×ˢ E)
  have hF : F.Countable := (countable_univ.prod he).image _
  apply hF.isSeparable.closure.mono
  rintro _ ⟨_, ⟨b,c,rfl⟩, rfl⟩
  have hc : Continuous (fun x : A => qmap B (x * (c : A))) :=
    (subspace B).continuous_mkQ.comp (continuous_id.mul continuous_const)
  rw [← closure_closure (s := F)]
  refine map_mem_closure (f := fun z : A => qmap B (z * (c : A))) (x := (b : A)*a) hc (hdcl ⟨b, rfl⟩) ?_
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  let d : D := ⟨x,hx⟩
  have hdx : (r d : A) * a = x := hr' d
  have hz : qmap B (y * (c : A)) = 0 :=
    (Submodule.Quotient.mk_eq_zero (subspace B)).mpr (B.mul_mem hy c.property)
  change qmap B ((x + y) * (c : A)) ∈ closure F
  rw [add_mul, map_add, hz, add_zero, ← hdx, mul_assoc]
  have hc' : Continuous (fun z : A => qmap B ((r d : A) * z)) :=
    (subspace B).continuous_mkQ.comp (continuous_const.mul continuous_id)
  refine map_mem_closure (f := fun z : A => qmap B ((r d : A) * z)) (x := a * (c : A)) hc' (hecl ⟨c, rfl⟩) ?_
  rintro _ ⟨⟨z,t⟩,⟨hz',ht⟩,rfl⟩
  have hzero : qmap B ((r d : A) * t) = 0 :=
    (Submodule.Quotient.mk_eq_zero (subspace B)).mpr (B.mul_mem (r d).property ht)
  refine ⟨(d,z),⟨mem_univ _, hz'⟩, ?_⟩
  change qmap B ((r d : A) * z) = qmap B ((r d : A) * (z + t))
  rw [mul_add, map_add, hzero, add_zero]

end PureSW
end

/-! Corollary 1.3. At each stage combine two earlier expressions and retain both B-actions and adjoints. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A] {B : StarSubalgebra ℂ A}

private structure Stable (B : StarSubalgebra ℂ A) (S : Set A) : Prop where
  left : ∀ b ∈ B, ∀ x ∈ S, b*x ∈ S
  right : ∀ x ∈ S, ∀ b ∈ B, x*b ∈ S
  adj : ∀ x ∈ S, star x ∈ S

private lemma stable_initial (B : StarSubalgebra ℂ A) {a : A} (ha : IsSelfAdjoint a) :
    Stable B ((B : Set A) ∪ doubleSet B a) := by
  constructor
  · rintro b hb x (hx | ⟨u,v,rfl⟩)
    · exact Or.inl (B.mul_mem hb hx)
    · refine Or.inr ⟨(⟨b,hb⟩ : B) * u, v, ?_⟩
      change b * ((u : A)*a*(v : A)) = b*(u : A)*a*(v : A)
      simp only [mul_assoc]
  · rintro x (hx | ⟨u,v,rfl⟩) b hb
    · exact Or.inl (B.mul_mem hx hb)
    · refine Or.inr ⟨u,v * (⟨b,hb⟩ : B),?_⟩
      exact mul_assoc _ _ _
  · rintro x (hx | ⟨u,v,rfl⟩)
    · exact Or.inl (star_mem (show x ∈ B from hx))
    · refine Or.inr ⟨star v, star u, ?_⟩
      rw [star_mul, star_mul, ha.star_eq, ← mul_assoc]
      rfl

private def growWords (S : Set A) : Set A := S ∪ (sumSet S S ∪ mulSet S S)

private theorem Stable.step {S : Set A} (hs : Stable B S) : Stable B (growWords S) := by
  constructor
  · rintro b hb x (hx | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩ | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩)
    · exact Or.inl (hs.left b hb x hx)
    · exact Or.inr (Or.inl ⟨(b*y,b*z),⟨hs.left b hb y hy, hs.left b hb z hz⟩,
        (mul_add b y z).symm⟩)
    · exact Or.inr (Or.inr ⟨(b*y,z),⟨hs.left b hb y hy,hz⟩,mul_assoc b y z⟩)
  · rintro x (hx | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩ | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩) b hb
    · exact Or.inl (hs.right x hx b hb)
    · exact Or.inr (Or.inl ⟨(y*b,z*b),⟨hs.right y hy b hb,hs.right z hz b hb⟩,
        (add_mul y z b).symm⟩)
    · exact Or.inr (Or.inr ⟨(y,z*b),⟨hy,hs.right z hz b hb⟩,(mul_assoc y z b).symm⟩)
  · rintro x (hx | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩ | ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩)
    · exact Or.inl (hs.adj x hx)
    · exact Or.inr (Or.inl ⟨(star y,star z),⟨hs.adj y hy,hs.adj z hz⟩,(star_add y z).symm⟩)
    · exact Or.inr (Or.inr ⟨(star z,star y),⟨hs.adj z hz,hs.adj y hy⟩,(star_mul y z).symm⟩)

theorem small_generated (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] {a : A}
    (ha : IsSelfAdjoint a) (h : IsSeparable (rightOrbit B a)) :
    Small B ((StarAlgebra.adjoin ℂ (insert a (B : Set A))).topologicalClosure : Set A) := by
  let F : ℕ → Set A := fun n =>
    Nat.rec (motive := fun _ => Set A) ((B : Set A) ∪ doubleSet B a) (fun _ s => growWords s) n
  have stable (n : ℕ) : Stable B (F n) := by
    induction n with
    | zero => exact stable_initial B ha
    | succ n ih => exact ih.step
  have small (n : ℕ) : Small B (F n) := by
    induction n with
    | zero => exact (small_subalgebra B).union (small_double B ha h)
    | succ n ih =>
      exact ih.union ((ih.add ih).union (ih.product (stable n).left (stable n).right))
  have hm : Monotone F :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  let U := ⋃ n, F n
  have hU (n : ℕ) : F n ⊆ U := subset_iUnion F n
  have hsmall : Small B U := by
    unfold Small U
    rw [image_iUnion]
    exact IsSeparable.iUnion small
  apply hsmall.closure.mono
  apply closure_mono
  have hpair {x y : A} (hx : x ∈ U) (hy : y ∈ U) : ∃ n, x ∈ F n ∧ y ∈ F n := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact ⟨max i j, hm (le_max_left i j) hi, hm (le_max_right i j) hj⟩
  intro x hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hb
    · refine hU 0 (Or.inr ⟨1,1,?_⟩)
      simp
    · exact hU 0 (Or.inl hb)
  | algebraMap z => exact hU 0 (Or.inl (B.algebraMap_mem z))
  | add x y _ _ hx hy =>
    obtain ⟨n,h1,h2⟩ := hpair hx hy
    exact hU (n+1) (Or.inr (Or.inl ⟨(x,y),⟨h1,h2⟩,rfl⟩))
  | mul x y _ _ hx hy =>
    obtain ⟨n,h1,h2⟩ := hpair hx hy
    exact hU (n+1) (Or.inr (Or.inr ⟨(x,y),⟨h1,h2⟩,rfl⟩))
  | star x _ hx =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hU n ((stable n).adj x hn)

/-- For B ≤ C, the isometry from C/(C ∩ B) into A/B transfers separability from its image. -/
theorem quotient_separable_inside (B C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]
    (hB : IsClosed (B : Set A)) (hBC : B ≤ C) (hs : Small B (C : Set A)) :
    SeparableSpace (Q (inside B C)) := by
  have hd : PreservesDistance B C := by
    intro x _
    rw [inter_eq_left.mpr (show (B : Set A) ⊆ C from hBC)]
  let f := quotientIsometry B C hd
  let _ : IsClosed (subspace B : Set A) := hB
  let _ : IsClosed (subspace (inside B C) : Set C) := inside_closed B C hB
  have hf : (Set.univ : Set (Q (inside B C))) ⊆ f ⁻¹' (qmap B '' (C : Set A)) := by
    intro z _
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (subspace (inside B C)) z
    exact ⟨x,x.property,rfl⟩
  exact isSeparable_univ_iff.mp ((f.isometry.isEmbedding.isInducing.isSeparable_preimage hs).mono hf)

/-- Reduce Corollary 1.3 to the common identity case of the main theorem. -/
theorem local_of_unital (hu : UnitalCase.{u}) : LocalStatement.{u} := by
  intro E _ D hD hsep a ha
  refine ⟨rightOrbit_separable_of_mem D, ?_⟩
  intro horb
  let _ : IsClosed (D : Set E) := hD
  let S := insert a (D : Set E)
  let C := (StarAlgebra.adjoin ℂ S).topologicalClosure
  let _ : IsClosed (C : Set E) := StarSubalgebra.isClosed_topologicalClosure _
  have hSC : S ⊆ (C : Set E) :=
    (StarAlgebra.subset_adjoin ℂ S).trans (StarSubalgebra.le_topologicalClosure _)
  have haC := hSC (mem_insert a (D : Set E))
  have hDC : D ≤ C := fun _ hx => hSC (Or.inr hx)
  have hq := quotient_separable_inside D C hD hDC (small_generated D ha horb)
  have hsepC := separates_inside_of_extension D C hDC hsep (pure_extension C)
  have heq := hu C (inside D C) (inside_closed D C hD) hsepC (Or.inr hq)
  exact StarSubalgebra.eq_top_iff.mp heq ⟨a,haC⟩

end PureSW
end