import SWStart.FactorReduction

/-! A projection whose range contains the range of an isometry is equivalent to the identity.
    The construction preserves commutation with a prescribed set. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generated_projection {w d : H →L[ℂ] H} (hw : star w*w = 1)
    (hs : star d = d) (hi : d*d = d) (ho : d*w = 0) :
    ∃ p : H →L[ℂ] H, star p = p ∧ p*p = p ∧ p*w*p = w*p ∧
      d + w*p*star w = p ∧
      ∀ T : H →L[ℂ] H, Commute T d → Commute T w →
        Commute (star T) d → Commute (star T) w → Commute p T := by
  let X : Set H := range (fun t : ℕ × H => (w^t.1*d) t.2)
  let M := Submodule.span ℂ X
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let p := K.starProjection
  have hp : IsStarProjection p := isStarProjection_starProjection
  have hpk (n : ℕ) (x : H) : (w^n*d) x ∈ K :=
    M.le_topologicalClosure (Submodule.subset_span ⟨(n,x),rfl⟩)
  have hpd : p*d = d := by
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.starProjection_eq_self_iff.mpr
    change d x ∈ K
    simpa only [pow_zero,one_mul] using hpk 0 x
  have inv (T : H →L[ℂ] H) (h : MapsTo T X X) : MapsTo T (K : Set H) K := by
    have hm : MapsTo T (M : Set H) M := by
      intro v hv
      change v ∈ Submodule.span ℂ X at hv
      induction hv using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span (h ha)
      | zero => rw [map_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
    exact hm.closure T.continuous
  have hwk : MapsTo w (K : Set H) K := by
    apply inv
    rintro _ ⟨⟨n,x⟩,rfl⟩
    exact ⟨(n+1,x),by
      change (w^(n+1)*d) x = w ((w^n*d) x)
      rw [pow_succ',mul_assoc,mul_apply_eq_comp]⟩
  have hpw : p*w*p = w*p := by
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (hwk (K.starProjection_apply_mem x))
  refine ⟨p,hp.2.star_eq,hp.1,hpw,?_,?_⟩
  · let q := d+w*p*star w
    have sq : star q = q := by
      simp only [q,star_add,hs,star_mul,star_star,hp.2.star_eq,mul_assoc]
    have hsubset : p*q=q := by unfold q; rw [mul_add,hpd,← mul_assoc,← mul_assoc,hpw]
    have hqp : q*p = q := by
      have h := congrArg star hsubset
      rwa [star_mul,sq,hp.2.star_eq] at h
    have hwd : star w*d = 0 := by
      have h := congrArg star ho
      rwa [star_mul,hs,star_zero] at h
    have hg (n : ℕ) : q*(w^n*d) = w^n*d := by
      cases n with
      | zero =>
        rw [pow_zero,one_mul]
        unfold q
        rw [add_mul,hi,mul_assoc,hwd,mul_zero,add_zero]
      | succ n =>
        have hpe : p*(w^n*d) = w^n*d :=
          ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr (hpk n x)
        have he : q*w = w*p := by unfold q; rw [add_mul,ho,zero_add,mul_assoc,hw,mul_one]
        rw [pow_succ',mul_assoc,← mul_assoc q,he,mul_assoc,hpe]
    have he : q*p = p := by
      apply ContinuousLinearMap.ext
      intro x
      change q (p x) = p x
      apply closure_minimal (s := (M : Set H)) _ (isClosed_eq q.continuous continuous_id)
        (K.starProjection_apply_mem x)
      intro y hy
      change y ∈ Submodule.span ℂ X at hy
      change q y = y
      induction hy using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨⟨n,z⟩,rfl⟩ := ha
        exact DFunLike.congr_fun (hg n) z
      | zero => exact map_zero q
      | add a b _ _ ha hb => rw [map_add,ha,hb]
      | smul c a _ ha => rw [map_smul,ha]
    exact hqp.symm.trans he
  · have hv (T : H →L[ℂ] H) (hd : Commute T d) (ht : Commute T w) :
        MapsTo T (K : Set H) K := by
      apply inv
      rintro _ ⟨⟨n,x⟩,rfl⟩
      exact ⟨(n,T x),DFunLike.congr_fun ((ht.pow_right n).mul_right hd).eq.symm x⟩
    intro T hd ht hd' ht'
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (T x) = T (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hv T hd ht (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hv (star T) hd' ht' hy)

theorem absorb_projection {w r : H →L[ℂ] H} (hw : star w*w = 1)
    (hs : star r = r) (hi : r*r = r) (he : r*w = w) :
    ∃ v : H →L[ℂ] H, star v*v = 1 ∧ v*star v = r ∧
      ∀ T : H →L[ℂ] H, Commute T r → Commute T w →
        Commute (star T) r → Commute (star T) w → Commute v T := by
  let d := 1-r
  have hd : star d = d := by rw [show d = 1-r from rfl,star_sub,star_one,hs]
  have hdd : d*d = d := by unfold d; rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]
  have hdw : d*w = 0 := by unfold d; rw [sub_mul,one_mul,he,sub_self]
  obtain ⟨p,hp,hpp,hpw,hq,hc⟩ := generated_projection hw hd hdd hdw
  let t := 1-p
  have st : star t = t := by unfold t; rw [star_sub,star_one,hp]
  have tt : t*t = t := by unfold t; rw [sub_mul,one_mul,mul_sub,mul_one,hpp,sub_self,sub_zero]
  have pt : p*t = 0 := by unfold t; rw [mul_sub,mul_one,hpp,sub_self]
  have tp : t*p = 0 := by unfold t; rw [sub_mul,one_mul,hpp,sub_self]
  have tw : t*(w*p) = 0 := by unfold t; rw [sub_mul,one_mul,← mul_assoc,hpw,sub_self]
  have wt : star (w*p)*t = 0 := by
    have h := congrArg star tw
    rwa [star_mul,st,star_zero] at h
  refine ⟨w*p+t,?_,?_,?_⟩
  · have ww : star (w*p)*(w*p) = p := by
      rw [star_mul,hp,mul_assoc,← mul_assoc (star w),hw,one_mul,hpp]
    rw [star_add,st,add_mul,mul_add,mul_add,ww,wt,tw,tt,add_zero,zero_add]
    unfold t
    abel
  · rw [star_add,st,star_mul,hp,add_mul,mul_add,mul_add,← mul_assoc, mul_assoc w p p,
      hpp, mul_assoc w p t,pt,mul_zero,← mul_assoc t,tp,zero_mul,tt,add_zero,zero_add]
    unfold d at hq
    unfold t
    conv => lhs; rhs; rhs; rw [← hq]
    abel
  · intro T hr ht hr' ht'
    have hpT := hc T ((Commute.one_right _).sub_right hr) ht
      ((Commute.one_right _).sub_right hr') ht'
    exact (ht.symm.mul_left hpT).add_left ((Commute.one_left _).sub_left hpT)

end PureSW
end