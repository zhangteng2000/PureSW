import SWStart.NormalDiagonal

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

/-- A projection in a concrete commutant algebra. -/
structure MvNProj (A : StarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop where
  mem : e ∈ commutantAlgebra A
  sa : star e = e
  sq : e*e = e

/-- A partial isometry between two projections. -/
structure MvNLink (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (e f U : H →L[ℂ] H) : Prop where
  mem : U ∈ commutantAlgebra A
  init : star U*U = e
  term : U*star U = f
  cut : U*e = U

def MvNLe (A : StarSubalgebra ℂ (H →L[ℂ] H)) (e f : H →L[ℂ] H) : Prop :=
  ∃ g U, MvNLink A e g U ∧ f*g = g

def MvNFinite (A : StarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop :=
  ∀ f, MvNProj A f → e*f = f → MvNLe A e f → f = e

theorem mvn_zero : MvNProj C 0 := ⟨zero_mem _,star_zero _,zero_mul _⟩
theorem mvn_one : MvNProj C 1 := ⟨one_mem _,star_one _,one_mul _⟩

theorem MvNProj.rev (hp : MvNProj C p) (hq : MvNProj C q)
    (h : q*p = p) : p*q = p := by
  simpa only [star_mul,hp.sa,hq.sa] using congrArg star h

theorem MvNProj.orth (hp : MvNProj C p) (hq : MvNProj C q)
    (h : q*p = 0) : p*q = 0 := by
  simpa only [star_mul,hp.sa,hq.sa,star_zero] using congrArg star h

theorem MvNProj.sub (hp : MvNProj C p) (hq : MvNProj C q)
    (h : p*q = q) : MvNProj C (p-q) := by
  refine ⟨(commutantAlgebra C).sub_mem hp.mem hq.mem, by rw [star_sub,hp.sa,hq.sa],?_⟩
  rw [sub_mul,mul_sub,mul_sub,h,hq.rev hp h,hp.sq,hq.sq,sub_self,sub_zero]

theorem MvNProj.bound (hp : MvNProj C p) : ‖p‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨hp.sq,hp.sa⟩

theorem MvNProj.link (hp : MvNProj C p) : MvNLink C p p p :=
  ⟨hp.mem,by rw [hp.sa,hp.sq],by rw [hp.sa,hp.sq],hp.sq⟩

theorem MvNLink.cut' (h : MvNLink C p q v) : q*v = v := by
  rw [← h.term,mul_assoc,h.init,h.cut]

theorem MvNLink.src (h : MvNLink C p q v) : MvNProj C p := by
  refine ⟨h.init ▸ (commutantAlgebra C).mul_mem (show star v ∈ commutantAlgebra C from star_mem h.mem) h.mem,
    by rw [← h.init,star_mul,star_star],?_⟩
  calc p*p = star v*v*p := by rw [h.init]
       _ = p := by rw [mul_assoc,h.cut,h.init]

theorem MvNLink.symm (h : MvNLink C p q v) : MvNLink C q p (star v) := by
  refine ⟨star_mem h.mem,by rw [star_star,h.term],by rw [star_star,h.init],?_⟩
  rw [← h.term]
  simpa only [star_mul,star_star] using congrArg star (show v*star v*v=v by rw [h.term,h.cut'])

theorem MvNLink.dst (h : MvNLink C p q v) : MvNProj C q := h.symm.src

theorem MvNLink.le (h : MvNLink C p q v) : MvNLe C p q := ⟨_,_,h,h.dst.sq⟩

theorem MvNLink.bound (h : MvNLink C p q v) : ‖v‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,sq,← CStarRing.norm_star_mul_self,h.init]
  exact h.src.bound

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem mvn_mul_chain {a b c : H →L[ℂ] H} (h : a*b=b) (k : b*c=c) :
    a*c=c := calc a*c = a*(b*c) := by rw [k]
                 _ = c := by rw [← mul_assoc,h,k]

theorem mvn_link_of_square (hp : MvNProj C p) (hv : v ∈ commutantAlgebra C)
    (he : star v*v=p) : MvNLink C p (v*star v) v := by
  refine ⟨hv,he,rfl,?_⟩
  have h : star (v*p-v)*(v*p-v)=0 := by
    rw [star_sub,star_mul,hp.sa,sub_mul,mul_sub,mul_sub,
      mul_assoc (p) (star v),← mul_assoc (star v) v,he,hp.sq,hp.sq,mul_assoc p (star v),he,hp.sq,sub_self]
  apply sub_eq_zero.mp
  have hn : ‖star (v*p-v)*(v*p-v)‖ = ‖v*p-v‖*‖v*p-v‖ := CStarRing.norm_star_mul_self
  rw [h,norm_zero] at hn
  exact norm_eq_zero.mp (eq_zero_of_mul_self_eq_zero hn.symm)

theorem MvNLe.of_op (hp : MvNProj C p) (hv : v ∈ commutantAlgebra C)
    (he : star v*v=p) (hq : q*v=v) : MvNLe C p q :=
  ⟨_,_,mvn_link_of_square hp hv he,by rw [← mul_assoc,hq]⟩

theorem MvNLe.op (h : MvNLe C p q) :
    ∃ v ∈ commutantAlgebra C, star v*v=p ∧ q*v=v := by
  obtain ⟨r,v,h,hr⟩ := h
  exact ⟨v,h.mem,h.init,mvn_mul_chain hr h.cut'⟩

theorem MvNLe.src (h : MvNLe C p q) : MvNProj C p := by
  obtain ⟨r,v,h,_⟩ := h
  exact h.src

theorem MvNProj.le (hp : MvNProj C p) (he : q*p=p) : MvNLe C p q :=
  ⟨_,_,hp.link,he⟩

theorem MvNLe.trans (h : MvNLe C p q) (k : MvNLe C q r) : MvNLe C p r := by
  obtain ⟨v,hv,hv₁,hv₂⟩ := h.op
  obtain ⟨w,hw,hw₁,hw₂⟩ := k.op
  refine MvNLe.of_op h.src (show w*v ∈ commutantAlgebra C from mul_mem hw hv) ?_ ?_
  · rw [star_mul,mul_assoc,← mul_assoc (star w),hw₁,hv₂,hv₁]
  · rw [← mul_assoc,hw₂]

theorem MvNLink.restrict (hv : MvNLink C p q v) (hr : MvNProj C r)
    (h : p*r=r) : MvNLink C r (v*r*star v) (v*r) := by
  have k := mvn_link_of_square hr (show v*r ∈ commutantAlgebra C from mul_mem hv.mem hr.mem)
    (by rw [star_mul,hr.sa,mul_assoc,← mul_assoc (star v),hv.init,h,hr.sq])
  rwa [star_mul,hr.sa,← mul_assoc,mul_assoc v r,hr.sq] at k

theorem MvNLink.add (hv : MvNLink C p q v) (hw : MvNLink C r s w)
    (ha : p*r=0) (hb : q*s=0) : MvNLink C (p+r) (q+s) (v+w) := by
  have h₁ : star v*w=0 := calc
    _ = star v*q*(s*w) := by rw [hw.cut',hv.symm.cut]
    _ = 0 := by rw [mul_assoc,← mul_assoc q,hb,zero_mul,mul_zero]
  have h₂ : star w*v=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star h₁
  have h₃ : v*star w=0 := calc
    _ = v*p*(r*star w) := by rw [hw.symm.cut',hv.cut]
    _ = 0 := by rw [mul_assoc,← mul_assoc p,ha,zero_mul,mul_zero]
  have h₄ : w*star v=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star h₃
  have h₅ : v*r=0 := calc
    _ = v*p*r := by rw [hv.cut]
    _ = 0 := by rw [mul_assoc,ha,mul_zero]
  have h₆ : w*p=0 := calc
    _ = w*r*p := by rw [hw.cut]
    _ = 0 := by rw [mul_assoc,hw.src.orth hv.src ha,mul_zero]
  refine ⟨add_mem hv.mem hw.mem,?_,?_,?_⟩
  · rw [star_add,add_mul,mul_add,mul_add,hv.init,hw.init,h₁,h₂,zero_add,add_zero]
  · rw [star_add,add_mul,mul_add,mul_add,hv.term,hw.term,h₃,h₄,zero_add,add_zero]
  · rw [add_mul,mul_add,mul_add,hv.cut,hw.cut,h₅,h₆,zero_add,add_zero]

theorem MvNLe.add (h : MvNLe C p q) (k : MvNLe C r s)
    (hq : MvNProj C q) (hs : MvNProj C s) (ha : p*r=0) (hb : q*s=0) :
    MvNLe C (p+r) (q+s) := by
  obtain ⟨t,v,hv,ht⟩ := h
  obtain ⟨u,w,hw,hu⟩ := k
  have a : q*u=0 := calc
    _ = q*(s*u) := by rw [hu]
    _ = 0 := by rw [← mul_assoc,hb,zero_mul]
  have b : s*t=0 := calc
    _ = s*(q*t) := by rw [ht]
    _ = 0 := by rw [← mul_assoc,hs.orth hq hb,zero_mul]
  have c : t*u=0 := calc
    _ = t*q*u := by rw [hv.dst.rev hq ht]
    _ = 0 := by rw [mul_assoc,a,mul_zero]
  exact ⟨_,_,hv.add hw ha c,by rw [add_mul,mul_add,mul_add,ht,hu,a,b,zero_add,add_zero]⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_star_projection (M : Submodule ℂ H) [CompleteSpace M]
    (hi : ∀ a ∈ C, MapsTo a (M : Set H) M) :
    MvNProj C M.starProjection := by
  constructor
  · apply commutant_iff.mpr
    intro a ha
    apply ContinuousLinearMap.ext
    intro x
    change M.starProjection (a x) = a (M.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hi a ha (M.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal M _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal M _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hi (star a) (star_mem ha) hy)
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h (x y : H) : ⟪M.starProjection x,y⟫_ℂ =
        ⟪M.starProjection x,M.starProjection y⟫_ℂ := by
      apply sub_eq_zero.mp
      rw [← inner_sub_right]
      exact (Submodule.mem_orthogonal M _).mp (Submodule.sub_starProjection_mem_orthogonal y)
        _ (M.starProjection_apply_mem x)
    rw [← adj_pair,h,← inner_conj_symm y (M.starProjection x),h x y,inner_conj_symm]
  · exact ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)

theorem mvn_kernel (ht : t ∈ commutantAlgebra C) :
    ∃ e, MvNProj C e ∧ ∀ x, e x=x ↔ t x=0 := by
  let M := t.ker
  let _ : CompleteSpace M := (t.isClosed_ker).completeSpace_coe
  refine ⟨M.starProjection,mvn_star_projection M ?_,fun _ => Submodule.starProjection_eq_self_iff⟩
  intro a ha x hx
  change t (a x)=0
  rw [show t (a x) = a (t x) from DFunLike.congr_fun (commutant_iff.mp ht a ha).eq x,
    show t x=0 from hx,map_zero]

theorem mvn_range (ht : t ∈ commutantAlgebra C) :
    ∃ e, MvNProj C e ∧ ∀ x, e x=x ↔ x ∈ t.range.topologicalClosure := by
  let M := t.range.topologicalClosure
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨M.starProjection,mvn_star_projection M ?_,fun _ => Submodule.starProjection_eq_self_iff⟩
  intro a ha
  have h : MapsTo a (t.range : Set H) t.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a x,DFunLike.congr_fun (commutant_iff.mp ht a ha).eq x⟩
  exact h.closure a.continuous

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_extend_operator (hs : s ∈ commutantAlgebra C) (ht : t ∈ commutantAlgebra C)
    (hn : ∀ x, ‖t x‖ = ‖s x‖) :
    ∃ e f v, MvNLink C e f v ∧ v*s=t ∧ star v*t=s ∧
      (∀ p, p*s=s → p*e=e) ∧ (∀ q, q*t=t → q*f=f) := by
  obtain ⟨e,he,he'⟩ := mvn_range hs
  let M := s.range.topologicalClosure
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsm (x : H) : s x ∈ M := s.range.le_topologicalClosure ⟨x,rfl⟩
  let d : H →ₗ[ℂ] M := s.toLinearMap.codRestrict M hsm
  have hd : DenseRange d := by
    intro z
    rw [closure_subtype]
    apply closure_mono _ z.property
    rintro _ ⟨a,rfl⟩
    exact ⟨d a,⟨a,rfl⟩,rfl⟩
  have hb : ∃ c : ℝ, ∀ x, ‖t.toLinearMap x‖ ≤ c * ‖d x‖ :=
    ⟨1,fun x => by rw [one_mul]; exact (hn x).le⟩
  let R := t.toLinearMap.extendOfNorm d
  have hR (x : H) : R (d x) = t x := LinearMap.extendOfNorm_eq hd hb x
  have hnorm (x : M) : ‖R x‖ = ‖x‖ :=
    hd.induction_on (p := fun z => ‖R z‖ = ‖z‖) x
      (isClosed_eq R.continuous.norm continuous_id.norm) (fun y => (congrArg norm (hR y)).trans (hn y))
  let u : M →ₗᵢ[ℂ] H := ⟨R.toLinearMap,hnorm⟩
  let E : H →L[ℂ] M := e.codRestrict M (fun z => (he' _).mp (DFunLike.congr_fun he.sq z))
  let v := R.comp E
  have hvs (x : H) : v (s x) = t x := by
    have hh : E (s x) = d x := Subtype.ext ((he' _).mpr (hsm x))
    change R (E (s x)) = t x
    rw [hh,hR]
  have hh (P : H → Prop) (hP : IsClosed {x | P x}) (h : ∀ x, P (s x)) (x) : P (e x) := by
    apply closure_minimal (s := Set.range s) _ hP ((he' _).mp (DFunLike.congr_fun he.sq x))
    rintro _ ⟨z,rfl⟩
    exact h z
  have hve (x : H) : v (e x) = v x :=
    congrArg R (show E (e x) = E x from Subtype.ext (DFunLike.congr_fun he.sq x))
  have hvc : v ∈ commutantAlgebra C := by
    apply commutant_iff.mpr
    intro a ha
    apply ContinuousLinearMap.ext
    intro x
    have h := hh (fun z => v (a z) = a (v z))
      (isClosed_eq (v.continuous.comp a.continuous) (a.continuous.comp v.continuous))
      (fun y => by
        rw [show a (s y) = s (a y) from DFunLike.congr_fun (commutant_iff.mp hs a ha).eq.symm y,
          hvs,hvs]
        exact DFunLike.congr_fun (commutant_iff.mp ht a ha).eq y) x
    change v (a (e x)) = a (v (e x)) at h
    rw [show a (e x) = e (a x) from DFunLike.congr_fun (commutant_iff.mp he.mem a ha).eq.symm x,
      hve,hve] at h
    exact h
  have hi : star v*v=e := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have hk : ⟪v y,v x⟫_ℂ = ⟪e y,e x⟫_ℂ := u.inner_map_map (E y) (E x)
    rw [mul_apply_eq_comp,← adj_pair v,hk,adj_pair e,he.sa,← mul_apply_eq_comp,he.sq]
  have hvt : v*s=t := ContinuousLinearMap.ext hvs
  refine ⟨_,_,_,mvn_link_of_square he hvc hi,hvt,?_,?_,?_⟩
  · rw [← hvt,← mul_assoc,hi]
    exact ContinuousLinearMap.ext fun x => (he' _).mpr (hsm x)
  · intro p hp
    exact ContinuousLinearMap.ext (hh (fun z => p z=z)
      (isClosed_eq p.continuous continuous_id) (fun x => DFunLike.congr_fun hp x))
  · intro q hq
    have heq : q*v=v := by
      apply ContinuousLinearMap.ext
      intro x
      have h := hh (fun z => q (v z)=v z)
        (isClosed_eq (q.continuous.comp v.continuous) v.continuous)
        (fun y => by rw [hvs]; exact DFunLike.congr_fun hq y) x
      change q (v (e x))=v (e x) at h
      rwa [hve] at h
    rw [← mul_assoc,heq]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_polar (ht : t ∈ commutantAlgebra C) :
    ∃ e f v, MvNLink C e f v ∧ t*e=t ∧ f*t=t ∧
      (∀ p, MvNProj C p → t*p=t → p*e=e) ∧ (∀ q, q*t=t → q*f=f) := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let S := CFC.sqrt (star t*t)
  have hs : star S = S := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have he : star S*S = star t*t := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have hcomm : S ∈ commutantAlgebra C := by
    apply commutant_iff.mpr
    intro a ha
    have hstar := commutant_iff.mp (show star t ∈ commutantAlgebra C from star_mem ht) a ha
    exact (hstar.mul_left (commutant_iff.mp ht a ha)).cfcₙ_nnreal NNReal.sqrt
  have hn (x : H) : ‖t x‖ = ‖S x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      adj_pair t,adj_pair S,← mul_apply_eq_comp,← mul_apply_eq_comp (star S),he]
  obtain ⟨e,f,v,hv,hs₁,hs₂,h₁,h₂⟩ := mvn_extend_operator hcomm ht hn
  have he' : e*S=S := by rw [← hs₂,← mul_assoc,hv.symm.cut']
  have he'' : S*e=S := by simpa only [star_mul,hv.src.sa,hs] using congrArg star he'
  refine ⟨e,f,v,hv,?_,?_,?_,h₂⟩
  · rw [← hs₁,mul_assoc,he'']
  · rw [← hs₁,← mul_assoc,hv.cut']
  · intro p hp hpt
    apply h₁
    have hh : S*p=S := by rw [← hs₂,mul_assoc,hpt]
    simpa only [star_mul,hp.sa,hs] using congrArg star hh

theorem mvn_piece (hf : FactorImage (commutantAlgebra C))
    (hp : MvNProj C p) (hq : MvNProj C q) (h₀ : p ≠ 0) (h₁ : q ≠ 0) :
    ∃ e f v, MvNLink C e f v ∧ p*e=e ∧ q*f=f ∧ e≠0 := by
  have hd : DoubleCommutes (commutantAlgebra C) p := fun _ h => h _ hp.mem
  have hn : ¬ ∀ a ∈ commutantAlgebra C, q*a*p=0 := fun h => h₁ (full_support hf hd h₀ h)
  push Not at hn
  obtain ⟨a,ha,hn⟩ := hn
  obtain ⟨e,f,v,hv,he,_,he₁,hf₁⟩ := mvn_polar
    (show q*a*p ∈ commutantAlgebra C from mul_mem (mul_mem hq.mem ha) hp.mem)
  refine ⟨e,f,v,hv,he₁ p hp (by rw [mul_assoc,hp.sq]),hf₁ q
    (by rw [← mul_assoc,← mul_assoc,hq.sq]),?_⟩
  rintro rfl
  exact hn (he.symm.trans (mul_zero _))

end PureSW
end
