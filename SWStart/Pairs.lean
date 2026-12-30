import SWStart.Reduction
import SWStart.RightAction
import Mathlib.Tactic.Linarith

/-! An alternative construction for §5. Approximate two coordinates simultaneously along the diagonal
    copy of B in A × A to extend two states that agree on the intersection. -/
noncomputable section
open Set Metric TopologicalSpace
open scoped ComplexOrder
namespace PureSW
universe u
variable {A : Type u} [CStarAlgebra A]

def diagHom (A : Type u) [CStarAlgebra A] : A →⋆ₐ[ℂ] (A × A) where
  toFun x := (x,x)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

abbrev diagB (B : StarSubalgebra ℂ A) := B.map (diagHom A)

/-- The distance condition for simultaneous approximation. -/
def PairDistance (B C : StarSubalgebra ℂ A) : Prop :=
  ∀ x y : C, ∀ ε : ℝ, 0 < ε →
    ∃ b : C, (b : A) ∈ B ∧
      dist ((x : A),(y : A)) ((b : A),(b : A)) <
        infDist ((x : A),(y : A)) (diagB B : Set (A × A)) + ε

theorem pair_hull (B : StarSubalgebra ℂ A) (s : Set A) (hs : IsSeparable s) :
    ∃ C : StarSubalgebra ℂ A, IsClosed (C : Set A) ∧ SeparableSpace C ∧
      s ⊆ (C : Set A) ∧ PairDistance B C := by
  let t := (diagHom A '' s) ∪ ({(1,0), (0,1)} : Set (A × A))
  have hc : Continuous (diagHom A) := continuous_id.prodMk continuous_id
  have ht : IsSeparable t := (hs.image hc).union
    ((Set.countable_singleton _).insert _).isSeparable
  obtain ⟨T,hT,hTs,hsub,hd⟩ := separable_hull (diagB B) t ht
  let C := T.comap (diagHom A)
  have hCs : (C : Set A) ⊆ Prod.fst '' (T : Set (A × A)) :=
    fun x hx => ⟨(x,x),hx,rfl⟩
  let _ : SeparableSpace T := hTs
  have hsep := (((IsSeparable.of_subtype (T : Set (A × A))).image continuous_fst).mono hCs).separableSpace
  have h10 : ((1,0) : A × A) ∈ T := hsub (Or.inr (Or.inl rfl))
  have h01 : ((0,1) : A × A) ∈ T := hsub (Or.inr (Or.inr rfl))
  refine ⟨C,hT.preimage hc,hsep,fun x hx => hsub (Or.inl ⟨x,hx,rfl⟩),?_⟩
  intro x y ε hε
  let p := ((x : A),(y : A))
  have hp : p ∈ T := by
    have hxx : ((x : A),(x : A)) ∈ T := x.property
    have hyy : ((y : A),(y : A)) ∈ T := y.property
    have hsum : ((x : A),(x : A)) * ((1,0) : A × A) +
        ((y : A),(y : A)) * ((0,1) : A × A) ∈ T :=
      T.add_mem (T.mul_mem hxx h10) (T.mul_mem hyy h01)
    simpa [p, Prod.mk_mul_mk, Prod.mk_add_mk] using hsum
  have hne : ((diagB B : Set (A × A)) ∩ (T : Set (A × A))).Nonempty :=
    ⟨0,(diagB B).zero_mem,T.zero_mem⟩
  have hlt := lt_add_of_pos_right (infDist p (diagB B : Set (A × A))) hε
  have hd' := hd p hp
  obtain ⟨z,⟨hz,hzt⟩,hdz⟩ := (infDist_lt_iff hne).mp (hd'.trans_lt hlt)
  obtain ⟨b,hb,rfl⟩ := hz
  exact ⟨⟨b,hzt⟩,hb,hdz⟩

theorem pair_preserves (B C : StarSubalgebra ℂ A) (hp : PairDistance B C) :
    PreservesDistance B C := by
  intro x hx
  have hne : ((B : Set A) ∩ (C : Set A)).Nonempty := ⟨0,B.zero_mem,C.zero_mem⟩
  refine le_antisymm ?_ (infDist_le_infDist_of_subset inter_subset_left hne)
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := hp ⟨x,hx⟩ ⟨x,hx⟩ ε hε
  have hi : Isometry (diagHom A) := Isometry.of_dist_eq fun a b => by
    change dist (a,a) (b,b) = dist a b
    rw [Prod.dist_eq,max_self]
  have hd := infDist_image (x := x) (t := (B : Set A)) hi
  change infDist (x,x) (diagB B : Set (A × A)) = _ at hd
  change dist (x,x) ((b : A),(b : A)) < infDist (x,x) _ + ε at hb'
  rw [hd, Prod.dist_eq, max_self] at hb'
  exact (infDist_le_dist_of_mem (show (b : A) ∈ (B : Set A) ∩ (C : Set A) from
    ⟨hb,b.property⟩)).trans_lt hb'

theorem state_of_positive_unital {f : A →L[ℂ] ℂ}
    (h : ∀ x, 0 ≤ f (star x * x)) (h1 : f 1 = 1) : f ∈ states A := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone f := by
    apply (monotone_iff_map_nonneg f).2
    intro a ha
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact h b
  have hn := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hm
  rw [h1, ← Complex.ofReal_one] at hn
  exact ⟨Complex.ofReal_injective hn,h⟩

/-- Choose extensions agreeing on B for two states that agree on the intersection. -/
theorem pair_state_extension (B C : StarSubalgebra ℂ A) [IsClosed (C : Set A)]
    (hp : PairDistance B C) {f g : C →L[ℂ] ℂ} (hf : f ∈ states C) (hg : g ∈ states C)
    (he : ∀ x : C, (x : A) ∈ B → f x = g x) :
    ∃ F G : A →L[ℂ] ℂ, F ∈ states A ∧ G ∈ states A ∧
      (∀ x : C, F x = f x) ∧ (∀ x : C, G x = g x) ∧ ∀ x ∈ B, F x = G x := by
  let S := (subspace C).prod (subspace C)
  let j : (A × A) →ₗ[ℂ] (A × A) := (LinearMap.fst ℂ A A).prod (-(LinearMap.snd ℂ A A))
  let V := subspace (diagB B)
  let p := (normSeminorm ℂ (Q (diagB B))).comp (V.mkQ.comp j)
  have hpc : Continuous p := by
    exact (V.continuous_mkQ.comp (continuous_fst.prodMk continuous_snd.neg)).norm
  let l : Module.Dual ℂ S :=
    { toFun := fun x => (f ⟨x.val.1,x.property.1⟩ + g ⟨x.val.2,x.property.2⟩) / 2
      map_add' := by
        intro x y
        let a : C := ⟨x.val.1,x.property.1⟩
        let b : C := ⟨x.val.2,x.property.2⟩
        let c : C := ⟨y.val.1,y.property.1⟩
        let d : C := ⟨y.val.2,y.property.2⟩
        change (f (a+c) + g (b+d)) / 2 = (f a + g b) / 2 + (f c + g d) / 2
        rw [map_add, map_add, add_add_add_comm, add_div]
      map_smul' := by
        intro r x
        let a : C := ⟨x.val.1,x.property.1⟩
        let b : C := ⟨x.val.2,x.property.2⟩
        change (f (r • a) + g (r • b)) / 2 = r • ((f a + g b) / 2)
        rw [map_smul,map_smul,← smul_add,smul_eq_mul,smul_eq_mul,mul_div_assoc] }
  have hl : ∀ x : S, ‖l x‖ ≤ p x := by
    intro x
    let a : C := ⟨x.val.1,x.property.1⟩
    let b : C := ⟨x.val.2,x.property.2⟩
    change ‖(f a + g b) / 2‖ ≤ ‖V.mkQ ((a : A),-(b : A))‖
    rw [quotient_norm_eq_infDist]
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨z,hz,hd⟩ := hp a (-b) ε hε
    apply lt_of_le_of_lt _ hd
    rw [Prod.dist_eq,dist_eq_norm, dist_eq_norm]
    change ‖(f a + g b) / 2‖ ≤ max ‖a - z‖ ‖-b - z‖
    rw [show -b - z = -(b + z) by rw [neg_add,sub_eq_add_neg],norm_neg]
    have h1 := f.le_opNorm (a-z)
    have h2 := g.le_opNorm (b+z)
    rw [hf.1,one_mul] at h1
    rw [hg.1,one_mul] at h2
    have heq : f a + g b = f (a-z) + g (b+z) := by
      rw [map_sub,map_add,he z hz,add_comm (g b),← add_assoc,sub_add_cancel]
    rw [heq,norm_div,Complex.norm_ofNat]
    have hm := norm_add_le (f (a-z)) (g (b+z))
    linarith [le_max_left ‖a-z‖ ‖b+z‖, le_max_right ‖a-z‖ ‖b+z‖]
  obtain ⟨H,hE,hbound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm S l hpc hl
  have hH : H ∈ states (A × A) := by
    apply state_of_contracting_unital
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      apply (hbound y).trans
      apply (Submodule.Quotient.norm_mk_le V (j y)).trans
      change ‖(y.1,-y.2)‖ ≤ 1 * ‖y‖
      simp [Prod.norm_def]
    · have heq : H 1 = (f 1 + g 1) / 2 := hE ⟨1,C.one_mem,C.one_mem⟩
      rw [heq,state_apply_one hf,state_apply_one hg,one_add_one_eq_two,div_self (by norm_num)]
  let F := (2 : ℂ) • H.comp (ContinuousLinearMap.inl ℂ A A)
  let G := (2 : ℂ) • H.comp (ContinuousLinearMap.inr ℂ A A)
  have hFE (x : C) : F (x : A) = f x := by
    have ht : H ((x : A),0) = (f x + g 0) / 2 := hE ⟨_,x.property,C.zero_mem⟩
    change 2 * H ((x : A),0) = f x
    rw [ht,map_zero,add_zero,mul_div_cancel₀ _ (by norm_num)]
  have hGE (x : C) : G (x : A) = g x := by
    have ht : H (0,(x : A)) = (f 0 + g x) / 2 := hE ⟨_,C.zero_mem,x.property⟩
    change 2 * H (0,(x : A)) = g x
    rw [ht,map_zero,zero_add,mul_div_cancel₀ _ (by norm_num)]
  refine ⟨F,G,state_of_positive_unital ?_ ((hFE 1).trans (state_apply_one hf)),
    state_of_positive_unital ?_ ((hGE 1).trans (state_apply_one hg)),hFE,hGE,?_⟩
  · intro x
    have hh := hH.2 (x,0)
    change 0 ≤ H (star x * x,star (0:A) * 0) at hh
    rw [mul_zero] at hh
    exact mul_nonneg (show (0:ℂ) ≤ 2 by norm_num) hh
  · intro x
    have hh := hH.2 (0,x)
    change 0 ≤ H (star (0:A) * 0,star x * x) at hh
    rw [mul_zero] at hh
    exact mul_nonneg (show (0:ℂ) ≤ 2 by norm_num) hh
  · intro x hx
    have hz := hbound (x,-x)
    change ‖H (x,-x)‖ ≤ ‖V.mkQ (x,- -x)‖ at hz
    have hm : V.mkQ (x,x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ⟨x,hx,rfl⟩
    rw [neg_neg,hm,norm_zero] at hz
    have ht := norm_le_zero_iff.mp hz
    have hsub : (x,-x) = ((x,0) : A × A) - (0,x) := by simp
    rw [hsub,map_sub] at ht
    change 2 * H (x,0) = 2 * H (0,x)
    rw [sub_eq_zero.mp ht]

end PureSW
end