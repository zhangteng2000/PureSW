import SWStart.MvNBasic

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

def MvNMatch (v : H →L[ℂ] H) (D : Set (H × H)) :=
  ∀ x y, (x,y) ∈ D → v x=y ∧ star v y=x

def MvNGraph (C : StarSubalgebra ℂ (H →L[ℂ] H))
    (p q : H →L[ℂ] H) (D : Set (H × H)) : Prop :=
  ∃ e f v, MvNLink C e f v ∧ p*e=e ∧ q*f=f ∧ MvNMatch v D

theorem mvn_fit_closed (D : Set (H × H)) :
    IsClosed {k : weakBall H | MvNMatch (ballOp k) D} := by
  have h : {k : weakBall H | MvNMatch (ballOp k) D} =
      ⋂ x : H, ⋂ y : H, ⋂ _ : (x,y)∈D, ⋂ z : H,
        {k : weakBall H | ⟪ballOp k x,z⟫_ℂ=⟪y,z⟫_ℂ ∧
          ⟪ballOp k z,y⟫_ℂ=⟪z,x⟫_ℂ} := by
    ext k
    simp only [mem_setOf,mem_iInter]
    constructor
    · intro hk x y hxy z
      rw [(hk x y hxy).1,adj_pair,(hk x y hxy).2]
      exact ⟨rfl,rfl⟩
    · intro hk x y hxy
      exact ⟨ext_inner_right ℂ (fun z => (hk x y hxy z).1),
        ext_inner_left ℂ (fun z => by rw [← adj_pair]; exact (hk x y hxy z).2)⟩
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun z => (isClosed_eq (ballOp_continuous x z) continuous_const).inter
      (isClosed_eq (ballOp_continuous z y) continuous_const)

theorem mvn_directed_fit {ι : Type*} [Nonempty ι] {D : ι → Set (H × H)}
    (hd : Directed (· ⊆ ·) D) (h : ∀ i, MvNGraph C p q (D i)) :
    ∃ v ∈ commutantAlgebra C, MvNMatch v (⋃ i,D i) := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  let S (i) := centralizerBall (C : Set (H →L[ℂ] H)) ∩
    {k : weakBall H | MvNMatch (ballOp k) (D i)}
  have hc (i) : IsClosed (S i) := (centralizerBall_closed _).inter (mvn_fit_closed _)
  have hu (i j : ι) (hij : D i ⊆ D j) : S i ⊇ S j :=
    fun _ hk => ⟨hk.1,fun x y hxy => hk.2 x y (hij hxy)⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨k,hi,hj⟩ := hd i j
    exact ⟨k,hu _ _ hi,hu _ _ hj⟩
  have hn (i) : (S i).Nonempty := by
    obtain ⟨e,f,v,hv,_,_,hg⟩ := h i
    obtain ⟨k,rfl⟩ := ballOp_surj v hv.bound
    exact ⟨k,commutant_iff.mp hv.mem,hg⟩
  obtain ⟨k,hk⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hn (fun i => (hc i).isCompact) hc
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  refine ⟨ballOp k,commutant_iff.mpr (mem_iInter.mp hk i).1,?_⟩
  intro x y hxy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hxy
  exact (mem_iInter.mp hk j).2 x y hj

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem MvNGraph.fixed {D : Set (H × H)} (h : MvNGraph C p q D)
    {x y : H} (hxy : (x,y) ∈ D) : p x=x ∧ q y=y := by
  obtain ⟨e,f,v,hv,hp,hq,hm⟩ := h
  obtain ⟨hx,hy⟩ := hm x y hxy
  have hv₁ := mvn_mul_chain hp hv.symm.cut'
  have hv₂ := mvn_mul_chain hq hv.cut'
  constructor
  · rw [← hy,← mul_apply_eq_comp,hv₁]
  · rw [← hx,← mul_apply_eq_comp,hv₂]

theorem mvn_graph_from_match {D : Set (H × H)} (hp : MvNProj C p) (hq : MvNProj C q)
    (ht : t ∈ commutantAlgebra C) (hm : MvNMatch t D)
    (h : ∀ x y, (x,y) ∈ D → p x=x ∧ q y=y) : MvNGraph C p q D := by
  let a := q*t*p
  have ha : a ∈ commutantAlgebra C := mul_mem (mul_mem hq.mem ht) hp.mem
  have hp' : a*p=a := by unfold a;rw [mul_assoc,hp.sq]
  have hq' : q*a=a := by unfold a;rw [← mul_assoc,← mul_assoc,hq.sq]
  have hh : MvNMatch a D := by
    intro x y hxy
    obtain ⟨hx,hy⟩ := h x y hxy
    obtain ⟨hx',hy'⟩ := hm x y hxy
    unfold a
    rw [star_mul,star_mul,hq.sa,hp.sa,mul_apply_eq_comp,hx,mul_apply_eq_comp,hx',hy,
      mul_apply_eq_comp,mul_apply_eq_comp,hy,hy',hx]
    exact ⟨rfl,rfl⟩
  obtain ⟨e,he,hker⟩ := mvn_kernel
    (show 1-star a*a ∈ commutantAlgebra C from sub_mem (one_mem _) (mul_mem (star_mem ha) ha))
  have hi : star a*a*e=e := by
    apply ContinuousLinearMap.ext
    intro x
    have hh := (hker (e x)).mp (DFunLike.congr_fun he.sq x)
    rw [sub_apply,one_apply_eq_self] at hh
    exact (sub_eq_zero.mp hh).symm
  have hk : p*star a=star a := by simpa only [star_mul,hp.sa] using congrArg star hp'
  have he' : p*e=e := mvn_mul_chain (show p*(star a*a)=star a*a by rw [← mul_assoc,hk]) hi
  have hv := mvn_link_of_square he (show a*e ∈ commutantAlgebra C from mul_mem ha he.mem)
    (by rw [star_mul,he.sa,mul_assoc,← mul_assoc (star a),hi,he.sq])
  refine ⟨e,_,_,hv,he',?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,hq']
  · intro x y hxy
    obtain ⟨hx,hy⟩ := hh x y hxy
    have hex : e x=x := (hker _).mpr (by
      rw [sub_apply,one_apply_eq_self,mul_apply_eq_comp,hx,hy,sub_self])
    rw [star_mul,he.sa,mul_apply_eq_comp a,mul_apply_eq_comp e,hex,hx,hy,hex]
    exact ⟨rfl,rfl⟩

theorem mvn_directed_graph {ι : Type*} [Nonempty ι] {D : ι → Set (H × H)}
    (hp : MvNProj C p) (hq : MvNProj C q)
    (hd : Directed (· ⊆ ·) D) (h : ∀ i, MvNGraph C p q (D i)) :
    MvNGraph C p q (⋃ i,D i) := by
  obtain ⟨v,hv,hm⟩ := mvn_directed_fit hd h
  refine mvn_graph_from_match hp hq hv hm ?_
  intro x y hxy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxy
  exact (h i).fixed hi

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_sub_orth (hp : MvNProj C p) (he : MvNProj C q)
    (hq : p*q=q) (h : (p-q)*r=r) : p*r=r ∧ q*r=0 := by
  refine ⟨mvn_mul_chain (show p*(p-q)=p-q by rw [mul_sub,hp.sq,hq]) h,?_⟩
  calc q*r = q*((p-q)*r) := by rw [h]
       _ = 0 := by rw [← mul_assoc,mul_sub,he.rev hp hq,he.sq,sub_self,zero_mul]

theorem MvNLink.fixed {x y : H} (h : MvNLink C p q v)
    (hx : v x=y) (hy : star v y=x) : p x=x ∧ q y=y := by
  rw [← h.init,← h.term,mul_apply_eq_comp,mul_apply_eq_comp v,hx,hy,hx]
  exact ⟨rfl,rfl⟩

def mvnPairs (v : H →L[ℂ] H) : Set (H × H) :=
  {z | v z.1 = z.2 ∧ star v z.2 = z.1}

theorem MvNLink.pairs (h : MvNLink C p q v) (x : H) : (p x,v x) ∈ mvnPairs v := by
  exact ⟨DFunLike.congr_fun h.cut x,DFunLike.congr_fun h.init x⟩

theorem MvNLink.more (h : MvNLink C p q v) (k : MvNLink C r s w)
    (ha : p*r=0) (hb : q*s=0) : mvnPairs v ⊆ mvnPairs (v+w) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change v x=y at hx
  change star v y=x at hy
  obtain ⟨hx',hy'⟩ := h.fixed hx hy
  have hz : w x = 0 := calc
    _ = w (r (p x)) := by rw [hx',← mul_apply_eq_comp,k.cut]
    _ = 0 := by rw [← mul_apply_eq_comp r,k.src.orth h.src ha,zero_apply,map_zero]
  have hz' : star w y = 0 := calc
    _ = star w (s (q y)) := by rw [hy',← mul_apply_eq_comp,k.symm.cut]
    _ = 0 := by rw [← mul_apply_eq_comp s,k.dst.orth h.dst hb,zero_apply,map_zero]
  change (v+w) x=y ∧ star (v+w) y=x
  rw [star_add,add_apply,add_apply,hx,hy,hz,hz',add_zero,add_zero]
  exact ⟨rfl,rfl⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_max_graph (hp : MvNProj C p) (hq : MvNProj C q) :
    ∃ D, Maximal (MvNGraph C p q) D := by
  let A := {D | MvNGraph C p q D}
  apply zorn_subset A
  intro c hc hc'
  rcases c.eq_empty_or_nonempty with hc₀ | hc₀
  · subst c
    exact ⟨∅,⟨0,0,0,(mvn_zero (C := C)).link,mul_zero _,mul_zero _,fun _ _ h => False.elim h⟩,
      fun _ h => False.elim h⟩
  let _ : Nonempty c := hc₀.to_subtype
  let D (i : c) := i.val
  have hD (i) : MvNGraph C p q (D i) := hc i.property
  have hd : Directed (· ⊆ ·) D := by
    intro i j
    obtain ⟨k,hk,hi,hj⟩ := hc'.directedOn _ i.property _ j.property
    exact ⟨⟨k,hk⟩,hi,hj⟩
  refine ⟨⋃ i,D i,mvn_directed_graph hp hq hd hD,?_⟩
  intro X hX
  exact subset_iUnion D (⟨X,hX⟩ : c)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_compare (hf : FactorImage (commutantAlgebra C))
    (hp : MvNProj C p) (hq : MvNProj C q) : MvNLe C p q ∨ MvNLe C q p := by
  obtain ⟨D,⟨e,f,v,hv,he,hf',hm⟩,hmax⟩ := mvn_max_graph hp hq
  by_cases h₀ : p-e=0
  · rw [sub_eq_zero.mp h₀]
    exact Or.inl ⟨_,_,hv,hf'⟩
  by_cases h₁ : q-f=0
  · rw [sub_eq_zero.mp h₁]
    exact Or.inr ⟨_,_,hv.symm,he⟩
  obtain ⟨r,s,w,hw,hr,hs,hne⟩ :=
    mvn_piece hf (hp.sub hv.src he) (hq.sub hv.dst hf') h₀ h₁
  obtain ⟨hr₁,hr₂⟩ := mvn_sub_orth hp hv.src he hr
  obtain ⟨hs₁,hs₂⟩ := mvn_sub_orth hq hv.dst hf' hs
  have hg : MvNGraph C p q (mvnPairs (v+w)) :=
    ⟨_,_,_,hv.add hw hr₂ hs₂,by rw [mul_add,he,hr₁],by rw [mul_add,hf',hs₁],
      fun _ _ h => h⟩
  have hd : D ⊆ mvnPairs v := by rintro ⟨x,y⟩ h;exact hm _ _ h
  have h : mvnPairs (v+w) ⊆ D := hmax hg (hd.trans (hv.more hw hr₂ hs₂))
  have hi : mvnPairs w ⊆ D := by
    rw [add_comm] at h
    exact (hw.more hv (hw.src.orth hv.src hr₂) (hw.dst.orth hv.dst hs₂)).trans h
  exfalso
  apply hne
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨hx,hy⟩ := hm _ _ (hi (hw.pairs x))
  have hfix := (hv.fixed hx hy).1
  rw [← mul_apply_eq_comp,hr₂] at hfix
  exact hfix.symm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem MvNFinite.below (hh : MvNFinite C r) (hr : MvNProj C r)
    (hp : MvNProj C p) (hrp : r*p=p) : MvNFinite C p := by
  intro q hq hpq h
  have hrq := mvn_mul_chain hrp hpq
  have hk := hr.sub hp hrp
  have ha : p*(r-p)=0 := by rw [mul_sub,hp.rev hr hrp,hp.sq,sub_self]
  have hb : q*(r-p)=0 := by rw [mul_sub,hq.rev hr hrq,hq.rev hp hpq,sub_self]
  have hm := h.add hk.link.le hq hk ha hb
  rw [add_sub_cancel] at hm
  have hf : MvNProj C (q+(r-p)) := (hq.link.add hk.link hb hb).src
  have he := hh _ hf (by rw [mul_add,hrq,mul_sub,hr.sq,hrp]) hm
  apply add_right_cancel (b := r-p)
  rw [he,add_sub_cancel]

theorem mvn_cancel_side (hr : MvNProj C r) (hf : MvNFinite C r)
    (hp : r*p=p) (hq : r*q=q) (h : MvNLink C p q v)
    (hc : MvNLe C (r-p) (r-q)) : ∃ w, MvNLink C (r-p) (r-q) w := by
  obtain ⟨s,w,k,hs⟩ := hc
  have ha : p*(r-p)=0 := by
    rw [mul_sub,h.src.rev hr hp,h.src.sq,sub_self]
  obtain ⟨hs₁,hs₂⟩ := mvn_sub_orth hr h.dst hq hs
  have hl := h.add k ha hs₂
  rw [add_sub_cancel] at hl
  have he := hf _ hl.dst (by rw [mul_add,hq,hs₁]) hl.le
  have hs' : s = r-q := by rw [← he,add_comm,add_sub_cancel_right]
  rw [← hs']
  exact ⟨w,k⟩

theorem mvn_cancel (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    (hp : r*p=p) (hq : r*q=q) (h : MvNLink C p q v) :
    ∃ w, MvNLink C (r-p) (r-q) w := by
  rcases mvn_compare hf (hr.sub h.src hp) (hr.sub h.dst hq) with h₁|h₂
  · exact mvn_cancel_side hr hfin hp hq h h₁
  · obtain ⟨w,hw⟩ := mvn_cancel_side hr hfin hq hp h.symm h₂
    exact ⟨_,hw.symm⟩

end PureSW
end
