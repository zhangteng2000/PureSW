import SWStart.MvNNormal

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

open Metric
variable {A : Type*} [CStarAlgebra A]

def mvnOrbitHull (D : StarSubalgebra ℂ A) (g : WeakDual ℂ A) :=
  ⋂₀ {S : Set (WeakDual ℂ A) | IsClosed S ∧ Convex ℝ S ∧ ∀ u, dualRotate D u g ∈ S}

theorem mvn_hull_intro {D : StarSubalgebra ℂ A} {g : WeakDual ℂ A}
    {S : Set (WeakDual ℂ A)} (hc : IsClosed S) (hv : Convex ℝ S)
    (h : ∀ u, dualRotate D u g ∈ S) : mvnOrbitHull D g ⊆ S := by
  exact sInter_subset_of_mem ⟨hc,hv,h⟩

theorem mvn_hull_bound (D : StarSubalgebra ℂ A) {g : WeakDual ℂ A}
    (hg : ‖g.toStrongDual‖ ≤ 1) :
    ∀ f ∈ mvnOrbitHull D g, ‖f.toStrongDual‖ ≤ 1 := by
  let S := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ A) 1
  have hc : IsClosed S := (WeakDual.isCompact_closedBall _ _).isClosed
  have hv : Convex ℝ S := by
    intro x hx y hy a b ha hb he
    change x.toStrongDual ∈ closedBall 0 1 at hx
    change y.toStrongDual ∈ closedBall 0 1 at hy
    exact (convex_closedBall (0 : StrongDual ℂ A) 1) hx hy ha hb he
  have h (u) : dualRotate D u g ∈ S := by
    have h' := dualRotate_dist D u g 0
    have hz : dualRotate D u 0 = 0 := by
      apply WeakDual.toStrongDual.injective
      apply ContinuousLinearMap.ext
      intro
      rfl
    rw [hz,map_zero,dist_zero_right,dist_zero_right] at h'
    change (dualRotate D u g).toStrongDual ∈ closedBall 0 1
    rwa [mem_closedBall,dist_zero_right,h']
  intro f hf
  have h₁ : f.toStrongDual ∈ closedBall 0 1 := mvn_hull_intro hc hv h hf
  rwa [mem_closedBall,dist_zero_right] at h₁

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

open Metric
variable {A : Type*} [CStarAlgebra A]

theorem mvn_hull_member (D : StarSubalgebra ℂ A) (g : WeakDual ℂ A) (u : unitary D) :
    dualRotate D u g ∈ mvnOrbitHull D g :=
  mem_sInter.mpr (fun S hS => hS.2.2 u)

theorem mvn_hull_fixed (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    {g : WeakDual ℂ A} (hg : ‖g.toStrongDual‖ ≤ 1)
    (hsep : IsSeparable (WeakDual.toStrongDual '' mvnOrbitHull D g)) :
    ∃ f ∈ mvnOrbitHull D g, ∀ a : A, ∀ b : D, f ((b:A)*a)=f (a*(b:A)) := by
  let S := mvnOrbitHull D g
  have hc : IsClosed S := isClosed_sInter (fun _ h => h.1)
  have hv : Convex ℝ S := by
    intro x hx y hy a b ha hb he
    exact mem_sInter.mpr (fun X h => h.2.1 (mem_sInter.mp hx X h) (mem_sInter.mp hy X h) ha hb he)
  have hk : IsCompact S := by
    apply (WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) 1).of_isClosed_subset hc
    intro f hf
    change f.toStrongDual ∈ closedBall 0 1
    rw [mem_closedBall,dist_zero_right]
    exact mvn_hull_bound D hg f hf
  have hn : S.Nonempty := ⟨_,mvn_hull_member D g 1⟩
  have hi : StableSet (dualRotate D) S := by
    intro u
    have hp : Convex ℝ (dualRotate D u ⁻¹' S) := by
      intro x hx y hy a b ha hb he
      exact hv (show dualRotate D u x ∈ S from hx)
        (show dualRotate D u y ∈ S from hy) ha hb he
    apply mvn_hull_intro (hc.preimage (dualRotate_cont D u)) hp
    intro v
    rw [mem_preimage,← dualRotate_mul]
    exact mvn_hull_member D g (u*v)
  have hb : Bornology.IsBounded (WeakDual.toStrongDual '' S) := by
    apply (isBounded_closedBall (x := (0 : StrongDual ℂ A)) (r := 1)).subset
    rintro _ ⟨f,hf,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact mvn_hull_bound D hg f hf
  have hinv (u : unitary D) : ∃ v, ∀ f, dualRotate D v (dualRotate D u f)=f ∧
      dualRotate D u (dualRotate D v f)=f := by
    refine ⟨u⁻¹,fun f => ?_⟩
    rw [← dualRotate_mul,← dualRotate_mul,inv_mul_cancel,mul_inv_cancel,dualRotate_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨f,hf,he⟩ := weak_fixed (dualRotate D) (dualRotate_cont D) ⟨1,dualRotate_one D⟩
    (fun u v => ⟨u*v,dualRotate_mul D u v⟩) hinv (dualRotate_dist D) S
    hk hn hi hv hsep hb
  exact ⟨f,hf,central_of_rotate D he⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] {D : StarSubalgebra ℂ A} {g f : WeakDual ℂ A}

theorem mvn_hull_eval (hf : f ∈ mvnOrbitHull D g) {a : A} {c : ℂ}
    (h : ∀ u, (dualRotate D u g) a=c) : f a=c := by
  have hc : IsClosed {k : WeakDual ℂ A | k a=c} :=
    isClosed_eq (WeakDual.eval_continuous _) continuous_const
  have hv : Convex ℝ {k : WeakDual ℂ A | k a=c} := by
    intro x hx y hy b d hb hd he
    change b • x a+d • y a=c
    rw [show x a=c from hx,show y a=c from hy,← add_smul,he,one_smul]
  exact mvn_hull_intro hc hv h hf

theorem mvn_hull_eval_le (hf : f ∈ mvnOrbitHull D g) {a : A} {c : ℝ}
    (h : ∀ u, ((dualRotate D u g) a).re≤c) : (f a).re≤c := by
  have hc : IsClosed {k : WeakDual ℂ A | (k a).re≤c} :=
    isClosed_le (Complex.continuous_re.comp (WeakDual.eval_continuous _)) continuous_const
  have hv : Convex ℝ {k : WeakDual ℂ A | (k a).re≤c} := by
    intro x hx y hy b d hb hd he
    change (b • x a+d • y a).re≤c
    rw [Complex.add_re,Complex.real_smul,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (show (x a).re≤c from hx) hb)
      (mul_le_mul_of_nonneg_left (show (y a).re≤c from hy) hd)).trans
      (by rw [← add_mul,he,one_mul])
  exact mvn_hull_intro hc hv h hf

theorem mvn_vector_range [SeparableSpace H] (τ : Rep A H) :
    IsSeparable (range (vectorFunctional τ)) := by
  apply (isSeparable_range (coefficient_cont τ)).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,x),rfl⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]
    {D : StarSubalgebra ℂ (commutantAlgebra C)}

theorem mvn_unit_conjugate (hp : MvNProj C p) (hpr : r*p=p)
    {u : H →L[ℂ] H} (hu : u ∈ commutantAlgebra C)
    (h₁ : star u*u=1) (h₂ : u*star u=1) (h₃ : Commute u r) :
    MvNLe C (star u*p*u) p ∧ r*(star u*p*u)=star u*p*u := by
  have hh : MvNLink C 1 1 u := ⟨hu,h₁,h₂,mul_one _⟩
  have hk := (hh.symm.restrict hp (one_mul p)).symm
  rw [star_star] at hk
  refine ⟨hk.le,?_⟩
  have hr : r*star u=star u*r := by
    calc r*star u = star u*(u*r)*star u := by rw [← mul_assoc,h₁,one_mul]
         _ = star u*r := by rw [h₃.eq,← mul_assoc,mul_assoc,h₂,mul_one]
  rw [← mul_assoc,← mul_assoc,hr,mul_assoc (star u) r,hpr]

theorem mvn_hull_tight (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    (hD : ∀ b : D, Commute b.val.val r)
    (x : H) {f : WeakDual ℂ (commutantAlgebra C)}
    (h : f ∈ mvnOrbitHull D (StrongDual.toWeakDual
      (vectorFunctional (commutantAlgebra C).subtype x))) :
    MvNTight hr f.toStrongDual := by
  intro P hP hR hm hl ε hε
  filter_upwards [mvn_uniform_small hf hr hfin hP hR hm hl x hε] with i hi
  apply mvn_hull_eval_le h (a := (hP i).elt)
  intro u
  have hu := unitary_in_ambient u
  let U := u.val.val.val
  have hc : star U*U=1 := congrArg Subtype.val hu.1
  have hd : U*star U=1 := congrArg Subtype.val hu.2
  obtain ⟨h₁,h₂⟩ := mvn_unit_conjugate (hP i) (hR i) u.val.val.property hc hd (hD u.val)
  exact hi _ h₁ h₂

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

def mvnCornerCenter (hr : MvNProj C r) : StarSubalgebra ℂ (commutantAlgebra C) :=
  StarSubalgebra.centralizer ℂ {hr.elt}

theorem mvnCornerCenter_commute (hr : MvNProj C r) (a : mvnCornerCenter hr) :
    Commute a.val.val r := by
  have ht := (StarSubalgebra.mem_centralizer_iff ℂ).mp a.property hr.elt (mem_singleton _)
  exact congrArg Subtype.val ht.1.symm

theorem mvnCornerCenter_mem (hr : MvNProj C r) (a : commutantAlgebra C)
    (h : Commute a.val r) : a ∈ mvnCornerCenter hr := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro b hb
  rw [mem_singleton_iff] at hb
  have he : hr.elt*a=a*hr.elt := Subtype.ext h.eq.symm
  rw [hb,hr.elt_sa]
  exact ⟨he,he⟩

theorem mvn_vector_on_proj (hr : MvNProj C r) (hn : r≠0) :
    ∃ x, ‖x‖=1 ∧ r x=x := by
  have h : ¬ ∀ x, r x=0 := fun he => hn (ContinuousLinearMap.ext he)
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact ⟨(‖r x‖ : ℂ)⁻¹ • r x,norm_smul_inv_norm (𝕜 := ℂ) hx,
    by rw [map_smul,← mul_apply_eq_comp,hr.sq]⟩

theorem mvnCornerCenter_closed (hr : MvNProj C r) :
    IsClosed (mvnCornerCenter hr : Set (commutantAlgebra C)) := by
  have he : (mvnCornerCenter hr : Set (commutantAlgebra C)) =
      {a : commutantAlgebra C | a*hr.elt=hr.elt*a} := by
    ext a
    exact ⟨fun h => Subtype.ext (mvnCornerCenter_commute hr ⟨a,h⟩).eq,
      fun h => mvnCornerCenter_mem hr a (congrArg Subtype.val (show a*hr.elt=hr.elt*a from h))⟩
  rw [he]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

theorem mvn_hull_state (hr : MvNProj C r)
    {D : StarSubalgebra ℂ (commutantAlgebra C)}
    (hD : ∀ b : D, Commute b.val.val r)
    {x : H} (hx : ‖x‖=1) (hrx : r x=x) {f : WeakDual ℂ (commutantAlgebra C)}
    (hf : f ∈ mvnOrbitHull D (StrongDual.toWeakDual
      (vectorFunctional (commutantAlgebra C).subtype x))) :
    f.toStrongDual ∈ states (commutantAlgebra C) ∧ f.toStrongDual hr.elt=1 := by
  let τ := (commutantAlgebra C).subtype
  let g := StrongDual.toWeakDual (vectorFunctional τ x)
  have hg : ‖g.toStrongDual‖≤1 := (unit_state τ hx).1.le
  constructor
  · apply state_of_contracting_unital (mvn_hull_bound D hg f hf)
    apply mvn_hull_eval hf (a := 1)
    intro u
    have hu := unitary_in_ambient u
    change g (star u.val.val*1*u.val.val)=1
    rw [mul_one,hu.1]
    change ⟪x,τ 1 x⟫_ℂ=1
    rw [map_one,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hx]
    simp
  · apply mvn_hull_eval hf (a := hr.elt)
    intro u
    have hu := unitary_in_ambient u
    have hc : hr.elt*u.val.val=u.val.val*hr.elt := Subtype.ext (hD u.val).eq.symm
    change g (star u.val.val*hr.elt*u.val.val)=1
    rw [mul_assoc,hc,← mul_assoc,hu.1,one_mul]
    change ⟪x,r x⟫_ℂ=1
    rw [hrx,inner_self_eq_norm_sq_to_K,hx]
    simp

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_corner_fixed [SeparableSpace H] (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r) (hne : r≠0) :
    ∃ y : Copies H, ‖y‖=1 ∧ repeatOp r y=y ∧
      ∀ a ∈ commutantAlgebra C, ∀ b ∈ commutantAlgebra C, Commute b r →
      ⟪y,repeatOp (b*a) y⟫_ℂ=⟪y,repeatOp (a*b) y⟫_ℂ := by
  let _ : IsClosed (commutantAlgebra C : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  obtain ⟨x,hx,hrx⟩ := mvn_vector_on_proj hr hne
  let τ := (commutantAlgebra C).subtype
  let π := copiesRep τ
  let D := mvnCornerCenter hr
  let _ : IsClosed (D : Set (commutantAlgebra C)) := mvnCornerCenter_closed hr
  let g := StrongDual.toWeakDual (vectorFunctional τ x)
  have hg : ‖g.toStrongDual‖ ≤ 1 := (unit_state τ hx).1.le
  have hn (f : WeakDual ℂ (commutantAlgebra C)) (h : f ∈ mvnOrbitHull D g) :
      ∃ y : Copies H, ‖y‖=1 ∧ vectorFunctional π y=f.toStrongDual := by
    obtain ⟨hs,he⟩ := mvn_hull_state hr (mvnCornerCenter_commute hr) hx hrx h
    exact mvn_normal_of_tight hr hs he
      (mvn_hull_tight hf hr hfin (mvnCornerCenter_commute hr) x h)
  let _ : SeparableSpace (Copies H) := copies_separable
  have hsep : IsSeparable (WeakDual.toStrongDual '' mvnOrbitHull D g) := by
    apply (mvn_vector_range π).mono
    rintro _ ⟨f,h,rfl⟩
    obtain ⟨y,_,hy⟩ := hn f h
    exact ⟨y,hy⟩
  obtain ⟨f,h,hc⟩ := mvn_hull_fixed D hg hsep
  obtain ⟨y,hy,he⟩ := hn f h
  have hu := (mvn_hull_state hr (mvnCornerCenter_commute hr) hx hrx h).2
  refine ⟨y,hy,mvn_unit_support hr π y hy (by rw [he,hu]),?_⟩
  intro a ha b hb hbr
  let A : commutantAlgebra C := ⟨a,ha⟩
  let B : commutantAlgebra C := ⟨b,hb⟩
  change vectorFunctional π y (B*A)=vectorFunctional π y (A*B)
  rw [he]
  exact hc A ⟨B,mvnCornerCenter_mem hr B hbr⟩

end PureSW
end
