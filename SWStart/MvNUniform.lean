import SWStart.MvNLimit

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_series {v : ℕ → H →L[ℂ] H}
    (h : ∀ i, v i ∈ commutantAlgebra C) (hn : ∀ i, ‖v i‖ ≤ 1) :
    ∃ t ∈ commutantAlgebra C, HasSum (fun i => ((1/2 : ℂ)^i) • v i) t := by
  let f (i : ℕ) := ((1/2 : ℂ)^i) • v i
  have hs : Summable f := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    intro i
    unfold f
    rw [norm_smul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by positivity) (hn _)
  refine ⟨_,commutant_iff.mpr ?_,hs.hasSum⟩
  intro a ha
  change (∑' i,f i)*a = a*(∑' i,f i)
  apply (hs.hasSum.mul_right a).unique
  have he : (fun i => f i*a) = (fun i => a*f i) := by
    ext i : 1
    unfold f
    rw [smul_mul_assoc,mul_smul_comm,(commutant_iff.mp (h i) a ha).eq]
  rw [he]
  exact hs.hasSum.mul_left a

theorem mvn_series_embed {P Q : ℕ → H →L[ℂ] H}
    (hl : ∀ i, MvNLe C (P i) (Q i)) (hq : ∀ i, MvNProj C (Q i))
    (ht : ∀ i, t*Q i=Q i) (ho : ∀ i j, i ≠ j → Q i*Q j=0) :
    ∃ e, MvNLe C e t ∧ ∀ i, e*P i=P i := by
  choose v hv h₁ h₂ using fun i => (hl i).op
  have hk (i) := mvn_link_of_square (hl i).src (hv i) (h₁ i)
  obtain ⟨u,hu,hs⟩ := mvn_series hv (fun i => (hk i).bound)
  obtain ⟨e,f,w,hw,he,_,_,hf⟩ := mvn_polar hu
  have htu : t*u=u := by
    apply (hs.mul_left t).unique
    have heq : (fun i => t*(((1/2 : ℂ)^i) • v i)) = (fun i => ((1/2 : ℂ)^i) • v i) := by
      ext i : 1
      rw [mul_smul_comm,mvn_mul_chain (ht i) (h₂ i)]
    rw [heq]
    exact hs
  refine ⟨e,⟨f,w,hw,hf _ htu⟩,fun i => ?_⟩
  have hu' : star (v i)*u=((1/2 : ℂ)^i) • P i := by
    apply (hs.mul_left (star (v i))).unique
    have hh : (fun j => star (v i)*(((1/2 : ℂ)^j) • v j)) =
        (fun j => if j=i then ((1/2 : ℂ)^i) • P i else 0) := by
      ext j : 1
      rw [mul_smul_comm]
      by_cases h : j=i
      · rw [ite_eq_left h,h,h₁]
      rw [ite_eq_right h]
      have hi : star (v i)*Q i=star (v i) := by
        simpa only [star_mul,(hq i).sa] using congrArg star (h₂ i)
      have hz : star (v i)*v j=0 := calc
        _ = star (v i)*Q i*(Q j*v j) := by rw [hi,h₂]
        _ = 0 := by rw [mul_assoc,← mul_assoc (Q i),ho i j (Ne.symm h),zero_mul,mul_zero]
      rw [hz,smul_zero]
    rw [hh]
    exact hasSum_ite_eq _ _
  have hh : star (v i)*u*e=star (v i)*u := by rw [mul_assoc,he]
  rw [hu',smul_mul_assoc] at hh
  have hh' := smul_right_injective (H →L[ℂ] H) (pow_ne_zero i (by norm_num : (1/2 : ℂ) ≠ 0)) hh
  simpa only [star_mul,(hl i).src.sa,hw.src.sa] using congrArg star hh'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_cluster {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n)) :
    ∃ a ∈ commutantAlgebra C,
      (∀ x y, Tendsto (fun n => ⟪P n x,y⟫_ℂ) alongNat (𝓝 ⟪a x,y⟫_ℂ)) ∧
      (∀ e : H →L[ℂ] H, (∀ᶠ n in atTop, e*P n=P n) → e*a=a) := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  choose v hv using fun n => ballOp_surj _ (hP n).bound
  let U := (Ultrafilter.of (atTop : Filter ℕ)).map v
  have hs : IsCompact (centralizerBall (C : Set (H →L[ℂ] H))) :=
    (centralizerBall_closed _).isCompact
  obtain ⟨k,hk,ht⟩ := hs.ultrafilter_le_nhds U (by
    apply le_principal_iff.mpr
    change ∀ᶠ n in alongNat, v n ∈ centralizerBall (C : Set (H →L[ℂ] H))
    exact Eventually.of_forall fun n => fun a ha => by
      rw [hv]
      exact commutant_iff.mp (hP n).mem a ha)
  have hl : Tendsto v alongNat (𝓝 k) := ht
  have he (x y) : Tendsto (fun n => ⟪P n x,y⟫_ℂ) alongNat (𝓝 ⟪ballOp k x,y⟫_ℂ) := by
    apply ((ballOp_continuous x y).continuousAt.tendsto.comp hl).congr'
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply,hv]
  refine ⟨_,commutant_iff.mpr hk,he,fun e h => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [mul_apply_eq_comp,adj_pair]
  apply tendsto_nhds_unique (he x (star e y))
  apply (he x y).congr'
  filter_upwards [h.filter_mono (show alongNat ≤ atTop from Ultrafilter.of_le _)] with n hn
  rw [← adj_pair,← mul_apply_eq_comp,hn]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_gap_skip (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hR : ∀ n, r*P n=P n) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hl : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (i : ℕ) (hi : P i ≠ 0) :
    ∀ᶠ n in atTop, i<n ∧ MvNLe C (P n) (P i-P n) := by
  have hn : ¬ ∀ k, i ≤ k → P i=P k := by
    intro h
    apply hi
    apply ContinuousLinearMap.ext
    intro x
    apply tendsto_nhds_unique (tendsto_const_nhds (x := P i x) (f := (atTop : Filter ℕ)))
    refine (hl x).congr' ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    exact DFunLike.congr_fun (h k hk).symm x
  push Not at hn
  obtain ⟨k,hik,hne⟩ := hn
  have hh := mvn_eventual_small hf hr hfin hP hR hm hl
    ((hP _).sub (hP _) (mvn_descend hP hm hik))
    (by rw [mul_sub,hR,hR]) (sub_ne_zero.mpr hne)
  filter_upwards [hh,eventually_ge_atTop k,eventually_gt_atTop i] with n ha hkn hin
  have he : (P i-P n)*(P i-P k)=P i-P k := by
    rw [sub_mul,mul_sub,mul_sub,(hP i).sq,mvn_descend hP hm hik,
      (hP n).rev (hP i) (mvn_descend hP hm hin.le),
      (hP n).rev (hP k) (mvn_descend hP hm hkn),sub_self,sub_zero]
  exact ⟨hin,ha.trans (((hP _).sub (hP _) (mvn_descend hP hm hik)).le he)⟩

theorem mvn_skip_seq {P : ℕ → H →L[ℂ] H} {B : ℕ → Prop}
    (hB : ∀ᶠ i in atTop, B i → P i≠0)
    (hh : ∀ i, P i≠0 → ∀ᶠ n in atTop, i<n ∧ MvNLe C (P n) (P i-P n))
    (hb : ∃ᶠ n in atTop, B n) :
    ∃ F : ℕ → ℕ, StrictMono F ∧ (∀ i, B (F i)) ∧
      ∀ i, MvNLe C (P (F (i+1))) (P (F i)-P (F (i+1))) := by
  let A := {n : ℕ | B n ∧ P n≠0}
  have ha : ∃ᶠ n in atTop, n ∈ A :=
    (hb.and_eventually hB).mono (fun n h => ⟨h.1,h.2 h.1⟩)
  have step (i : A) : ∃ j : A, i.val<j.val ∧ MvNLe C (P j.val) (P i.val-P j.val) := by
    obtain ⟨n,hn,h⟩ := (ha.and_eventually (hh i.val i.property.2)).exists
    exact ⟨⟨n,hn⟩,h⟩
  choose f h using step
  obtain ⟨n,hn⟩ := ha.exists
  let g (i : ℕ) := Nat.rec (motive := fun _ => A) (⟨n,hn⟩ : A) (fun _ => f) i
  exact ⟨fun i => (g i).val,strictMono_nat_of_lt_succ (fun i => (h (g i)).1),
    fun i => (g i).property.1,fun i => (h (g i)).2⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_tail_embed {P Q : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hQ : ∀ n, MvNLe C (Q (n+1)) (P n-P (n+1))) (n : ℕ) :
    ∃ e, MvNLe C e (P n) ∧ ∀ᶠ k in atTop, e*Q k=Q k := by
  let A (j : ℕ) := P (n+j)-P (n+j+1)
  have ha (j) : MvNProj C (A j) := (hP _).sub (hP _) (hm _)
  have ht (j) : P n*A j=A j := by
    unfold A
    rw [mul_sub,mvn_descend hP hm (show n≤n+j by omega),
      mvn_descend hP hm (show n≤n+j+1 by omega)]
  have hx (i j : ℕ) (hij : i<j) : A i*A j=0 := by
    unfold A
    rw [sub_mul,mul_sub,mul_sub,
      mvn_descend hP hm (show n+i≤n+j by omega),
      mvn_descend hP hm (show n+i≤n+j+1 by omega),
      mvn_descend hP hm (show n+i+1≤n+j by omega),
      mvn_descend hP hm (show n+i+1≤n+j+1 by omega),sub_self]
  have ho (i j : ℕ) (hij : i≠j) : A i*A j=0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hx i j h
    · exact (ha i).orth (ha j) (hx j i h)
  obtain ⟨e,he,h⟩ := mvn_series_embed (P := fun j => Q (n+j+1)) (Q := A)
    (fun j => hQ _) ha ht ho
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_gt_atTop n] with k hk
  have h' := h (k-(n+1))
  change e * Q (n+(k-(n+1))+1) = Q (n+(k-(n+1))+1) at h'
  rwa [show n+(k-(n+1))+1=k by omega] at h'

theorem mvn_vanish_cluster (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    {P Q : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hR : ∀ n, r*P n=P n) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hl : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (hQ : ∀ n, MvNProj C (Q n)) (hrq : ∀ n, r*Q n=Q n) (h : ∀ n, MvNLe C (Q (n+1)) (P n-P (n+1))) :
    ∀ x y, Tendsto (fun n => ⟪Q n x,y⟫_ℂ) alongNat (𝓝 0) := by
  obtain ⟨a,ha,ht,hk⟩ := mvn_cluster hQ
  obtain ⟨e,f,u,hu,_,hfa,_,hf'⟩ := mvn_polar ha
  have hs (n) : MvNLe C f (P n) := by
    obtain ⟨z,hz,hz'⟩ := mvn_tail_embed hP hm h n
    exact (hu.dst.le (hf' _ (hk _ hz'))).trans hz
  have hrf : r*f=f := hf' _ (hk _ (Eventually.of_forall hrq))
  have hz := mvn_lower_vanish hf hr hfin hP hR hm hl hrf hs
  rw [hz,zero_mul] at hfa
  intro x y
  simpa only [← hfa,zero_apply,inner_zero_left] using ht x y

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_uniform_small (hf : FactorImage (commutantAlgebra C))
    (hr : MvNProj C r) (hfin : MvNFinite C r)
    {P : ℕ → H →L[ℂ] H} (hP : ∀ n, MvNProj C (P n))
    (hR : ∀ n, r*P n=P n) (hm : ∀ n, P n*P (n+1)=P (n+1))
    (hl : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (x : H) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ q, MvNLe C q (P n) → r*q=q → (⟪x,q x⟫_ℂ).re ≤ ε := by
  let B (n : ℕ) := ∃ q, MvNLe C q (P n) ∧ r*q=q ∧ ε < (⟪x,q x⟫_ℂ).re
  by_contra hn
  have hb : ∃ᶠ n in atTop, B n := by
    intro h
    apply hn
    apply h.mono
    intro n hh q hq hrq
    exact le_of_not_gt fun h' => hh ⟨q,hq,hrq,h'⟩
  have hne (n) (h : B n) : P n≠0 := by
    obtain ⟨q,hq,_,h⟩ := h
    obtain ⟨v,_,hv,hv'⟩ := hq.op
    intro he
    rw [he,zero_mul] at hv'
    rw [← hv',mul_zero] at hv
    rw [← hv,zero_apply,inner_zero_right,Complex.zero_re] at h
    exact hε.not_gt h
  obtain ⟨F,hF,hf',hd⟩ := mvn_skip_seq (Eventually.of_forall hne)
    (mvn_gap_skip hf hr hfin hP hR hm hl) hb
  choose Q hq hrq hg using hf'
  have hh := mvn_vanish_cluster hf hr hfin (P := fun i => P (F i))
    (fun i => hP _) (fun i => hR _)
    (fun i => mvn_descend hP hm (hF.monotone (Nat.le_succ i)))
    (fun y => (hl y).comp hF.tendsto_atTop) (Q := Q) (fun i => (hq i).src)
    hrq (fun i => (hq _).trans (hd i)) x x
  have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (Complex.continuous_re.continuousAt.tendsto.comp hh)
    (Eventually.of_forall (fun i => show ε ≤ (⟪Q i x,x⟫_ℂ).re by
      rw [← inner_conj_symm,Complex.conj_re];exact (hg i).le))
  exact hε.not_ge h0

end PureSW
end
