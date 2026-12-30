import SWStart.MvNCompare

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem MvNLink.comp (h : MvNLink C p q v) (k : MvNLink C q r w) :
    MvNLink C p r (w*v) := by
  refine ⟨mul_mem k.mem h.mem,?_,?_,by rw [mul_assoc,h.cut]⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star w),k.init,h.cut',h.init]
  · rw [star_mul,← mul_assoc,mul_assoc w v,h.term,k.cut,k.term]

theorem mvn_extend_link (hf : FactorImage (commutantAlgebra C))
    (ht : MvNProj C t) (hfin : MvNFinite C t)
    (h : MvNLink C p q v) (k : MvNLink C p s w)
    (hqt : t*q=q) (hst : t*s=s) :
    ∃ u, MvNLink C t t u ∧ u*w=v := by
  have ha := k.symm.comp h
  obtain ⟨z,hz⟩ := mvn_cancel hf ht hfin hst hqt ha
  have hu := ha.add hz (by rw [mul_sub,k.dst.rev ht hst,k.dst.sq,sub_self])
    (by rw [mul_sub,h.dst.rev ht hqt,h.dst.sq,sub_self])
  rw [add_sub_cancel,add_sub_cancel] at hu
  have hw : (t-s)*w=0 := by rw [sub_mul,mvn_mul_chain hst k.cut',k.cut',sub_self]
  have he : z*w=0 := calc
    _ = z*(t-s)*w := by rw [hz.cut]
    _ = 0 := by rw [mul_assoc,hw,mul_zero]
  exact ⟨_,hu,by rw [add_mul,mul_assoc,k.init,h.cut,he,add_zero]⟩

theorem mvn_extend_embed (hf : FactorImage (commutantAlgebra C))
    (ht : MvNProj C t) (hfin : MvNFinite C t)
    (h : MvNLink C p q v) (hq : t*q=q)
    (hpr : r*p=p) (hk : MvNLe C r t) :
    ∃ s w, MvNLink C r s w ∧ t*s=s ∧ mvnPairs v ⊆ mvnPairs w := by
  obtain ⟨s,w,k,hs⟩ := hk
  have hk' := k.restrict h.src hpr
  have hst : t*(w*p*star w)=w*p*star w := by
    rw [← mul_assoc,← mul_assoc,mvn_mul_chain hs k.cut']
  obtain ⟨u,hu,huw⟩ := mvn_extend_link hf ht hfin h hk' hq hst
  have hsq : star (u*w)*(u*w)=r := by
    rw [star_mul,mul_assoc,← mul_assoc (star u),hu.init,mvn_mul_chain hs k.cut',k.init]
  have hw := mvn_link_of_square k.src (show u*w ∈ commutantAlgebra C from mul_mem hu.mem k.mem) hsq
  refine ⟨_,_,hw,by rw [← mul_assoc,← mul_assoc,hu.cut'],?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨hx',_⟩ := h.fixed (x := x) (y := y) hx hy
  have ha : (u*w) x=y := by
    rw [← hx',← mul_apply_eq_comp,mul_assoc,huw]
    exact hx
  change (u*w) x=y ∧ star (u*w) y=x
  refine ⟨ha,?_⟩
  rw [← ha,← mul_apply_eq_comp,hsq,← hx',← mul_apply_eq_comp,hpr,hx']

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

/-- A finite target projection allows compatible extensions of embeddings along an increasing sequence. -/
theorem mvn_upper_embed (hf : FactorImage (commutantAlgebra C))
    (ht : MvNProj C t) (hfin : MvNFinite C t)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNLe C (P n) t)
    (hm : ∀ n, P (n+1)*P n=P n) :
    ∃ e, MvNLe C e t ∧ ∀ n, e*P n=P n := by
  let A (n : ℕ) := {D : Set (H × H) | ∃ q v, MvNLink C (P n) q v ∧ t*q=q ∧ D=mvnPairs v}
  have hd : ∀ n (d : A n), ∃ f : A (n+1), d.val ⊆ f.val := by
    intro n d
    obtain ⟨q,v,hv,hq,he⟩ := d.property
    obtain ⟨s,w,hw,hs,hv'⟩ := mvn_extend_embed hf ht hfin hv hq (hm n) (hP (n+1))
    exact ⟨⟨mvnPairs w,s,w,hw,hs,rfl⟩,by rw [he];exact hv'⟩
  choose F hF using hd
  obtain ⟨s,w,hw,hs⟩ := hP 0
  let D : ∀ n, A n := Nat.rec (motive := fun n => A n) ⟨mvnPairs w,s,w,hw,hs,rfl⟩ F
  let G (n : ℕ) := (D n).val
  have hmon : Monotone G := monotone_nat_of_le_succ (fun n => hF n (D n))
  have hdir : Directed (· ⊆ ·) G := by
    intro i j
    exact ⟨max i j,hmon (le_max_left _ _),hmon (le_max_right _ _)⟩
  have hg (n) : MvNGraph C 1 t (G n) := by
    obtain ⟨q,v,hv,hq,he⟩ := (D n).property
    refine ⟨P n,q,v,hv,one_mul _,hq,?_⟩
    unfold G
    rw [he]
    exact fun _ _ h => h
  obtain ⟨e,f,v,hv,_,he,hg'⟩ := mvn_directed_graph mvn_one ht hdir hg
  refine ⟨e,⟨f,v,hv,he⟩,fun n => ?_⟩
  obtain ⟨q,u,hu,_,hu'⟩ := (D n).property
  apply ContinuousLinearMap.ext
  intro x
  have hmem : (P n x,u x) ∈ G n := by unfold G;rw [hu'];exact hu.pairs x
  obtain ⟨hx,hy⟩ := hg' _ _ (mem_iUnion.mpr ⟨n,hmem⟩)
  exact (hv.fixed hx hy).1

theorem mvn_upper_le (hf : FactorImage (commutantAlgebra C))
    (ht : MvNProj C t) (hfin : MvNFinite C t)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNLe C (P n) t)
    (hm : ∀ n, P (n+1)*P n=P n) (hp : MvNProj C p)
    (hl : ∀ e, MvNProj C e → (∀ n, e*P n=P n) → e*p=p) : MvNLe C p t := by
  obtain ⟨e,he,hle⟩ := mvn_upper_embed hf ht hfin hP hm
  exact (hp.le (hl e he.src hle)).trans he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_complement (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    (hp : r*p=p) (hq : MvNProj C q) (hqr : r*q=q)
    (h : MvNLe C p q) : MvNLe C (r-q) (r-p) := by
  obtain ⟨s,v,hv,hs⟩ := h
  obtain ⟨w,hw⟩ := mvn_cancel hf hr hfin hp (mvn_mul_chain hqr hs) hv
  have hm : (r-s)*(r-q)=r-q := by
    rw [sub_mul,mul_sub,mul_sub,hr.sq,hqr,hv.dst.rev hr (mvn_mul_chain hqr hs),
      hv.dst.rev hq hs,sub_self,sub_zero]
  exact ((hr.sub hq hqr).le hm).trans hw.symm.le

theorem mvn_lower_vanish (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hR : ∀ n, r*P n=P n) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hl : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (hp : r*p=p) (h : ∀ n, MvNLe C p (P n)) : p=0 := by
  have ht := hr.sub (h 0).src hp
  have htr : r*(r-p)=r-p := by rw [mul_sub,hr.sq,hp]
  have h₁ (n) := mvn_complement hf hr hfin hp (hP n) (hR n) (h n)
  have h₂ (n) : (r-P (n+1))*(r-P n)=r-P n := by
    rw [sub_mul,mul_sub,mul_sub,hr.sq,hR,(hP _).rev hr (hR _),
      (hP _).rev (hP _) (hm n),sub_self,sub_zero]
  have h₃ : MvNLe C r (r-p) := by
    refine mvn_upper_le hf ht (hfin.below hr ht htr) (P := fun n => r-P n) h₁ h₂ hr ?_
    intro e _ he
    apply ContinuousLinearMap.ext
    intro x
    have ha : Tendsto (fun n => (r-P n) x) atTop (𝓝 (r x)) := by
      simpa only [sub_apply,sub_zero] using
        (tendsto_const_nhds (x := r x) (f := atTop)).sub (hl x)
    apply tendsto_nhds_unique (e.continuous.continuousAt.tendsto.comp ha)
    exact ha.congr' (Eventually.of_forall fun n => (DFunLike.congr_fun (he n) x).symm)
  have he := hfin _ ht htr h₃
  exact sub_eq_self.mp he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_descend {P : ℕ → H →L[ℂ] H}
    (hP : ∀ n, MvNProj C (P n)) (hm : ∀ n, P n*P (n+1)=P (n+1))
    {m n : ℕ} (h : m ≤ n) : P m*P n=P n := by
  induction h with
  | refl => exact (hP _).sq
  | step h ih => exact mvn_mul_chain ih (hm _)

theorem mvn_eventual_small (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hR : ∀ n, r*P n=P n) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hl : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (hp : MvNProj C p) (hpr : r*p=p) (hne : p ≠ 0) :
    ∀ᶠ n in atTop, MvNLe C (P n) p := by
  have hh : ¬ ∀ n, MvNLe C p (P n) :=
    fun h => hne (mvn_lower_vanish hf hr hfin hP hR hm hl hpr h)
  push Not at hh
  obtain ⟨m,h⟩ := hh
  have hk := (mvn_compare hf hp (hP m)).resolve_left h
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ((hP n).le (mvn_descend hP hm hn)).trans hk

theorem mvn_norm_diff (hp : MvNProj C p) (hq : MvNProj C q)
    (h : p*q=q) (x : H) : ‖p x-q x‖^2 = ‖p x‖^2 - ‖q x‖^2 := by
  have he : ⟪p x,q x⟫_ℂ = ⟪q x,q x⟫_ℂ := by
    rw [adj_pair p,adj_pair q,hp.sa,hq.sa,← mul_apply_eq_comp p,← mul_apply_eq_comp q,h,hq.sq]
  rw [norm_sub_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq]
  ring

theorem mvn_cauchy {P : ℕ → H →L[ℂ] H}
    (hP : ∀ n, MvNProj C (P n)) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (x : H) : CauchySeq (fun n => P n x) := by
  let f (n : ℕ) := ‖P n x‖^2
  have he {m n : ℕ} (h : m ≤ n) : ‖P m x-P n x‖^2 = f m - f n :=
    mvn_norm_diff (hP m) (hP n) (mvn_descend hP hm h) x
  have ha : Antitone f := by
    intro i j hij
    exact sub_nonneg.mp ((he hij) ▸ sq_nonneg _)
  have hb : BddBelow (range f) := ⟨0,by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (tendsto_atTop_ciInf ha hb |>.eventually
    (gt_mem_nhds (lt_add_of_pos_right (⨅ n,f n) (sq_pos_of_pos hε)))).exists
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [he hn]
  linarith [ciInf_le hb n]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_strong_inf {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hm : ∀ n, P n*P (n+1)=P (n+1)) :
    ∃ e, MvNProj C e ∧ (∀ x, Tendsto (fun n => P n x) atTop (𝓝 (e x))) ∧
      (∀ n, P n*e=e) ∧ (∀ x, (∀ n, P n x=x) → e x=x) := by
  choose f hf using fun x => cauchySeq_tendsto_of_complete (mvn_cauchy hP hm x)
  let g : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hf (x+y))
        exact ((hf x).add (hf y)).congr' (Eventually.of_forall fun n => (map_add _ _ _).symm)
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (hf (a • x))
        exact ((hf x).const_smul a).congr' (Eventually.of_forall fun n => (map_smul _ _ _).symm) }
  have hb (x : H) : ‖g x‖ ≤ 1*‖x‖ :=
    le_of_tendsto (hf x).norm (Eventually.of_forall fun n =>
      ((P n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hP n).bound (norm_nonneg _)))
  let e := g.mkContinuous 1 hb
  have hl (x) : Tendsto (fun n => P n x) atTop (𝓝 (e x)) := hf x
  have he (n) : P n*e=e := by
    apply ContinuousLinearMap.ext
    intro x
    apply tendsto_nhds_unique ((P n).continuous.continuousAt.tendsto.comp (hl x))
    refine (hl x).congr' ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (DFunLike.congr_fun (mvn_descend hP hm hi) x).symm
  have hfix (x) (hx : ∀ n, P n x=x) : e x=x :=
    tendsto_nhds_unique (hl x) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx n).symm))
  refine ⟨e,⟨commutant_iff.mpr ?_,?_,?_⟩,hl,he,hfix⟩
  · intro a ha
    apply ContinuousLinearMap.ext
    intro x
    apply tendsto_nhds_unique (hl (a x))
    exact (a.continuous.continuousAt.tendsto.comp (hl x)).congr'
      (Eventually.of_forall fun n => DFunLike.congr_fun (commutant_iff.mp (hP n).mem a ha).eq.symm x)
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [← adj_pair]
    apply tendsto_nhds_unique ((hl y).inner tendsto_const_nhds)
    exact (tendsto_const_nhds.inner (hl x)).congr'
      (Eventually.of_forall fun n => by dsimp only;rw [adj_pair (P n),(hP n).sa])
  · exact ContinuousLinearMap.ext fun x => hfix _ (fun n => DFunLike.congr_fun (he n) x)

end PureSW
end
