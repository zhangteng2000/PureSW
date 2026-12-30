import SWStart.MvNPeel

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_threshold (ha : t ∈ commutantAlgebra C) (hp : MvNProj C p)
    (ht : t*p=t) :
    ∃ q, MvNProj C q ∧ Commute q p ∧ (∀ x, ‖q x‖ ≤ ‖t x‖) ∧ ‖t*(1-q)‖ ≤ 1 := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let S := star t*t-1
  have hs : IsSelfAdjoint S := by unfold S IsSelfAdjoint; rw [star_sub,star_mul,star_star,star_one]
  have hm : S ∈ commutantAlgebra C := sub_mem (mul_mem (star_mem ha) ha) (one_mem _)
  have hs' : Commute S p := by
    have hh : p*star t=star t := by simpa only [star_mul,hp.sa] using congrArg star ht
    change (star t*t-1)*p=p*(star t*t-1)
    rw [sub_mul,mul_sub,mul_assoc,ht,← mul_assoc,hh,one_mul,mul_one]
  have hpos (T : H →L[ℂ] H) (ht : 0 ≤ T) (y) : 0 ≤ qv T y := by
    have h := qv_squares (CFC.sqrt T) y
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ht] at h
  obtain ⟨q,hq,hq',h₁,h₂,hc⟩ := support_for_sign S
  have hmem : q ∈ commutantAlgebra C := by
    apply commutant_iff.mpr
    intro a h
    exact hc a (commutant_iff.mp hm _ h) (commutant_iff.mp hm _ (star_mem h))
  have hq₀ : MvNProj C q := ⟨hmem,hq,hq'⟩
  have hqp := hc p hs' (by rw [hp.sa];exact hs')
  have h₃ : S⁺*q=S⁺ := by
    simpa only [star_mul,hq,(CFC.posPart_nonneg S).isSelfAdjoint.star_eq] using congrArg star h₁
  have he : q*(star t*t)=S⁺+q := by
    have hh : q*S=S⁺ := by
      calc q*S = q*(S⁺-S⁻) := by rw [CFC.posPart_sub_negPart S hs]
           _ = S⁺ := by rw [mul_sub,h₁,h₂,sub_zero]
    unfold S at hh
    rw [mul_sub,mul_one] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hk (x) : qv (star t*t) x=‖t x‖^2 := by
    simpa only [mul_one,qv_one] using (qv_pull t 1 x)
  have hqu : Commute q (star t*t) := by
    have hh := congrArg star he
    rw [star_mul,star_mul,star_star,hq,star_add,hq,(CFC.posPart_nonneg S).isSelfAdjoint.star_eq] at hh
    exact he.trans hh.symm
  have ha₁ (x) : ‖q x‖^2≤‖t (q x)‖^2 := by
    rw [← hk,← qv_pull,hq,he,add_mul,h₃,hq']
    have hh : qv (S⁺+q) x=qv S⁺ x+qv q x := by
      simp only [qv,add_apply,inner_add_right,map_add]
    rw [hh,qv_proj hq hq']
    exact le_add_of_nonneg_left (hpos _ (CFC.posPart_nonneg S) _)
  have ha₂ (x) : ‖t (q x)‖^2≤‖t x‖^2 := by
    have h := qv_squares (t*(1-q)) x
    have hh : q*(star t*t)*q=q*(star t*t) := by rw [he,add_mul,h₃,hq']
    rw [star_mul,star_sub,star_one,hq,mul_assoc,← mul_assoc (star t),
      mul_sub (star t*t),mul_one,← hqu.eq,sub_mul,one_mul,mul_sub q,← mul_assoc q q,
      hq',sub_self,sub_zero] at h
    rw [← hk,← hk,← qv_pull,hq,hh]
    exact sub_nonneg.mp (by rw [← qv_sub]; exact h)
  refine ⟨q,hq₀,hqp,fun x => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ha₁ x).trans (ha₂ x)),?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,mul_apply_eq_comp]
  let d := 1-q
  have hd := (mvn_one (C := C)).sub hq₀ (one_mul q)
  have hm₁ : d*S= -S⁻ := by
    unfold d
    calc (1-q)*S = (1-q)*(S⁺-S⁻) := by rw [CFC.posPart_sub_negPart S hs]
         _ = -S⁻ := by rw [sub_mul,one_mul,mul_sub,h₁,h₂]; abel
  have hneg : qv S (d x)≤0 := by
    rw [← qv_pull,hd.sa,hm₁,neg_mul,show S⁻*d=S⁻ by
      have h' := congrArg star h₂
      rw [star_mul,hq,(CFC.negPart_nonneg S).isSelfAdjoint.star_eq,star_zero] at h'
      unfold d; rw [mul_sub,mul_one,h',sub_zero],qv_neg]
    exact neg_nonpos.mpr (hpos _ (CFC.negPart_nonneg S) _)
  unfold S at hneg
  rw [qv_sub,hk,qv_one] at hneg
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonpos.mp hneg)).trans
    (hd.norm_apply x)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_threshold_cut (ha : t ∈ commutantAlgebra C) (hp : MvNProj C p) :
    ∃ e, MvNProj C e ∧ p*e=e ∧ (∀ x, ‖e x‖ ≤ ‖t (p x)‖) ∧ ‖t*(p-e)‖ ≤ 1 := by
  obtain ⟨q,hq,hpq,hb,hc⟩ := mvn_threshold
    (show t*p ∈ commutantAlgebra C from mul_mem ha hp.mem) hp (by rw [mul_assoc,hp.sq])
  have he : MvNProj C (p*q) := by
    refine ⟨mul_mem hp.mem hq.mem,by rw [star_mul,hq.sa,hp.sa,hpq.eq],?_⟩
    rw [← mul_assoc,mul_assoc p q,hpq.eq,← mul_assoc,hp.sq,mul_assoc,hq.sq]
  refine ⟨p*q,he,by rw [← mul_assoc,hp.sq],fun x => (hp.norm_apply (q x)).trans (hb x),?_⟩
  rwa [mul_assoc,mul_sub,mul_one] at hc

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K A : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A]

def MvNInvisible (σ : Rep A K) (τ : Rep A H) (z : K) : Prop :=
  ∀ (b : A) (x : H) (N : ℝ),
    ∃ a : A, ‖star (σ a) (σ b z)-(N : ℂ) • σ b z‖^2 + ‖τ a x‖^2 < 1

theorem mvn_dual_invisible (σ : Rep A K) (τ : Rep A H)
    (z : MvNDuo K H)
    (h : ∀ a ∈ commutantAlgebra (MvNImage (mvnDualRep σ τ)),
      mvnOp (0 : K →L[ℂ] K) (1 : H →L[ℂ] H) (a z)=0) :
    MvNInvisible (mvnDualRep σ τ) τ z := by
  let R := mvnDualRep σ τ
  let q := mvnOp (0 : K →L[ℂ] K) (1 : H →L[ℂ] H)
  have hq : MvNProj (MvNImage R) q := (mvnDual_proj σ τ).2
  intro b x N
  have h' (a) (ha : a ∈ commutantAlgebra (MvNImage R)) : q (a (R b z))=0 := by
    have hb : R b ∈ MvNImage R := ⟨b,by trivial,rfl⟩
    have hc := (commutant_iff.mp ha _ hb).eq
    have hc' := (commutant_iff.mp hq.mem _ hb).eq
    rw [← mul_apply_eq_comp a,hc,mul_apply_eq_comp,← mul_apply_eq_comp q,hc',
      mul_apply_eq_comp,show q (a z)=0 from h a ha,map_zero]
  let u := mvnVec (0 : K) x
  have hx : q u=u := rfl
  obtain ⟨_,⟨a,_,rfl⟩,he⟩ := mvn_singular_approx hq h' hx N zero_lt_one
  have hh : ‖R a u‖^2=‖τ a x‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖σ a 0‖^2+‖τ a x‖^2=_
    rw [map_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  refine ⟨a,?_⟩
  rw [← hh]
  exact he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

def MvNProj.elt (hp : MvNProj C p) : commutantAlgebra C := ⟨p,hp.mem⟩

theorem MvNProj.elt_sa (hp : MvNProj C p) : star hp.elt=hp.elt := Subtype.ext hp.sa
theorem MvNProj.elt_sq (hp : MvNProj C p) : hp.elt*hp.elt=hp.elt := Subtype.ext hp.sq

theorem MvNProj.map (hp : MvNProj C p)
    [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : Rep (commutantAlgebra C) K) :
    MvNProj (⊥ : StarSubalgebra ℂ (K →L[ℂ] K)) (σ hp.elt) := by
  refine ⟨commutant_iff.mpr ?_,by rw [← map_star,hp.elt_sa],by rw [← map_mul,hp.elt_sq]⟩
  intro a ha
  obtain ⟨z,rfl⟩ := StarSubalgebra.mem_bot.mp ha
  exact Algebra.commutes z _ |>.symm

theorem mvn_project_error (hp : MvNProj C p) (hq : MvNProj C q)
    (h : p*q=q) {v : H →L[ℂ] H} (hv : ‖v*(p-q)‖ ≤ 1) (x : H)
    {N : ℝ} (hn : 0 < N)
    (ha : ‖star v (p x)-(N : ℂ) • p x‖ ≤ 1) :
    N*‖p x-q x‖ ≤ ‖x‖+1 := by
  let d := p-q
  have hd := hp.sub hq h
  have h₁ : ‖star (v*d) (p x)‖ ≤ ‖x‖ := by
    apply le_trans ((star (v*d)).le_opNorm _)
    rw [norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (hp.norm_apply x)
  have h₂ := (hd.norm_apply _).trans ha
  rw [map_sub,map_smul,← mul_apply_eq_comp (p-q),← hd.sa,← star_mul,hd.sa,
    ← mul_apply_eq_comp (p-q) p,sub_mul,hp.sq,hq.rev hp h,sub_apply] at h₂
  let b := (N : ℂ) • (p x-q x)
  let a := star (v*d) (p x)
  have h₃ : ‖b‖≤‖x‖+1 := by
    calc ‖b‖ = ‖a-(a-b)‖ := by rw [sub_sub_cancel]
         _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  unfold b at h₃
  rwa [norm_smul,Complex.norm_of_nonneg hn.le] at h₃

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

theorem mvn_invisible_loss (hp : MvNProj C p)
    {σ : Rep (commutantAlgebra C) K} {z : K}
    (hz : MvNInvisible σ (commutantAlgebra C).subtype z)
    (x : H) {δ : ℝ} (hδ : 0<δ) :
    ∃ q, ∃ hq : MvNProj C q, p*q=q ∧ ‖q x‖ ≤ 1 ∧
      ‖σ hp.elt z - σ hq.elt z‖ < δ := by
  let N := (‖z‖+2)/δ
  have hn : 0<N := by unfold N;positivity
  obtain ⟨a,ha⟩ := hz hp.elt (p x) N
  obtain ⟨q,hq,h,h₁,h₂⟩ := mvn_threshold_cut (C := C) a.property hp
  refine ⟨q,hq,h,(h₁ x).trans ?_,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    have hq' : ‖a.val (p x)‖^2 < 1 := (le_add_of_nonneg_left (sq_nonneg _)).trans_lt ha
    exact hq'.le.trans (by norm_num)
  · have hq' : σ hp.elt * σ hq.elt=σ hq.elt := by
      rw [← map_mul,show hp.elt*hq.elt=hq.elt from Subtype.ext h]
    have hv : ‖σ a * (σ hp.elt - σ hq.elt)‖ ≤ 1 := by
      rw [← map_sub,← map_mul]
      exact (NonUnitalStarAlgHom.norm_apply_le σ _).trans h₂
    have he : ‖star (σ a) (σ hp.elt z)-(N : ℂ) • σ hp.elt z‖ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [one_pow]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans ha.le
    have hf := mvn_project_error (hp.map σ) (hq.map σ) hq' hv z hn he
    apply lt_of_mul_lt_mul_left _ hn.le
    apply hf.trans_lt
    rw [show N*δ=‖z‖+2 from div_mul_cancel₀ _ hδ.ne']
    linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

omit [CompleteSpace H] in
theorem mvn_zero_on_dense [SeparableSpace H] (v : H →L[ℂ] H)
    (h : ∀ n, ‖v (denseSeq H n)‖ ≤ 1) : v=0 := by
  have hb (x : H) : ‖v x‖ ≤ 1 :=
    (denseRange_denseSeq H).induction_on (p := fun z => ‖v z‖ ≤ 1) x
      (isClosed_le v.continuous.norm continuous_const) h
  apply ContinuousLinearMap.ext
  intro x
  by_contra hn
  have he : v x≠0 := hn
  let c : ℂ := ↑(2/‖v x‖)
  have hh := hb (c • x)
  unfold c at hh
  rw [map_smul,norm_smul,Complex.norm_of_nonneg (by positivity : 0≤2/‖v x‖),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)] at hh
  norm_num at hh

theorem mvn_vanish_invisible [SeparableSpace H] (hr : MvNProj C r)
    {σ : Rep (commutantAlgebra C) K} {z : K}
    (hz : MvNInvisible σ (commutantAlgebra C).subtype z) (he : σ hr.elt z=z)
    (ht : ∀ (P : ℕ → H →L[ℂ] H) (hP : ∀ i, MvNProj C (P i)),
      (∀ i, r*P i=P i) → (∀ i, P i*P (i+1)=P (i+1)) →
      (∀ x, Tendsto (fun i => P i x) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ‖σ (hP i).elt z‖^2≤ε) : z=0 := by
  by_contra hne
  let ε := ‖z‖/2
  have hε : 0<ε := half_pos (norm_pos_iff.mpr hne)
  let A := {p : H →L[ℂ] H | ∃ hp : MvNProj C p, r*p=p ∧ ε<‖σ hp.elt z‖}
  have hn : r ∈ A := ⟨hr,hr.sq,by rw [he];unfold ε;linarith [norm_pos_iff.mpr hne]⟩
  have step (i : ℕ) (p : A) : ∃ q : A, p.val*q.val=q.val ∧ ‖q.val (denseSeq H i)‖ ≤ 1 := by
    obtain ⟨hp,hrp,hb⟩ := p.property
    obtain ⟨q,hq,hq',hn',he'⟩ := mvn_invisible_loss hp hz (denseSeq H i) (sub_pos.mpr hb)
    have hh := norm_sub_norm_le (σ hp.elt z) (σ hq.elt z)
    exact ⟨⟨q,hq,mvn_mul_chain hrp hq',by linarith⟩,hq',hn'⟩
  choose F hF using step
  let G : ℕ → A := Nat.rec (motive := fun _ => A) ⟨r,hn⟩ F
  let P (i : ℕ) := (G i).val
  have hP (i) : MvNProj C (P i) := (G i).property.choose
  have hpr (i) : r*P i=P i := (G i).property.choose_spec.1
  have hmon (i) : P i*P (i+1)=P (i+1) := (hF i (G i)).1
  obtain ⟨e,he',hl,hd,_⟩ := mvn_strong_inf hP hmon
  have h0 : e=0 := by
    apply mvn_zero_on_dense
    intro i
    have h : ‖P (i+1) (denseSeq H i)‖≤1 := (hF i (G i)).2
    have hh := (he'.norm_apply _).trans h
    rwa [← mul_apply_eq_comp,he'.rev (hP (i+1)) (hd (i+1))] at hh
  rw [h0] at hl
  obtain ⟨i,hi⟩ := (ht P hP hpr hmon hl (ε^2) (sq_pos_of_pos hε)).exists
  have hb : ε < ‖σ (hP i).elt z‖ := (G i).property.choose_spec.2
  exact hb.not_ge (le_of_sq_le_sq hi hε.le)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K A : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A]

theorem mvn_peel_sum {σ : Rep A K} {τ : Rep A H}
    {z : MvNDuo K H}
    (hz : mvnOp (1 : K →L[ℂ] K) (0 : H →L[ℂ] H) z=z)
    {P : ℕ → MvNDuo K H →L[ℂ] MvNDuo K H} {e : MvNDuo K H →L[ℂ] MvNDuo K H}
    (h : MvNPeeling (MvNImage (mvnDualRep σ τ)) (mvnOp 1 0) (mvnOp 0 1) z P e)
    (he : e z=0) :
    ∃ x : ℕ → H, ∀ a : A,
      Tendsto (fun n => ∑ i ∈ Finset.range n, ⟪x i,τ a (x i)⟫_ℂ)
        atTop (𝓝 ⟪z,(mvnDualRep σ τ) a z⟫_ℂ) := by
  let π := mvnDualRep σ τ
  choose v hv hi ht using fun i => (h.pieces i).op
  let x (i : ℕ) := (v i z).snd
  refine ⟨x,fun a => ?_⟩
  have ha : π a ∈ MvNImage π := ⟨a,by trivial,rfl⟩
  let f (i) := ⟪z,π a (P i z)⟫_ℂ
  have hx (i) : ⟪x i,τ a (x i)⟫_ℂ=f i-f (i+1) := by
    have hu : (v i z).fst=0 := by
      have hh : mvnVec (0:K) ((v i z).snd) = v i z := DFunLike.congr_fun (ht i) z
      exact (congrArg (fun w : MvNDuo K H => w.fst) hh).symm
    have hk : ⟪x i,τ a (x i)⟫_ℂ = ⟪v i z,π a (v i z)⟫_ℂ := by
      change _ = ⟪(v i z).fst,σ a (v i z).fst⟫_ℂ + ⟪x i,τ a (x i)⟫_ℂ
      rw [hu,inner_zero_left,zero_add]
    rw [hk,← mul_apply_eq_comp (π a),← (commutant_iff.mp (hv i) _ ha).eq,
      mul_apply_eq_comp (v i),adj_pair (v i),← mul_apply_eq_comp (star (v i)),
      hi,sub_apply,inner_sub_right]
    have hc n := (commutant_iff.mp (h.proj n).mem _ ha).eq
    unfold f
    rw [← mul_apply_eq_comp (P i),← mul_apply_eq_comp (P (i+1)),hc,hc]
    rfl
  have hh (n) : ∑ i ∈ Finset.range n, ⟪x i,τ a (x i)⟫_ℂ = f 0-f n := by
    simp_rw [hx]
    exact Finset.sum_range_sub' f n
  have h0 : f 0=⟪z,π a z⟫_ℂ := by unfold f;rw [h.initial,hz]
  have hl : Tendsto f atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := z) (f := (atTop : Filter ℕ))).inner (𝕜 := ℂ)
      ((π a).continuous.continuousAt.tendsto.comp (h.limit z))
    rw [he,map_zero,inner_zero_right] at hh
    exact hh
  simp_rw [hh,h0]
  simpa only [sub_zero] using (tendsto_const_nhds (x := ⟪z,π a z⟫_ℂ)).sub hl

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K A : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A]

theorem mvn_sum_vector (τ : Rep A H) (g : A →L[ℂ] ℂ) (x : ℕ → H)
    (h : ∀ a, Tendsto (fun n => ∑ i ∈ Finset.range n, ⟪x i,τ a (x i)⟫_ℂ) atTop (𝓝 (g a))) :
    ∃ u : Copies H, vectorFunctional (copiesRep τ) u = g := by
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, ‖x i‖^2) atTop (𝓝 (g 1).re) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp (h 1)
    have he (i) : (⟪x i,τ 1 (x i)⟫_ℂ).re=‖x i‖^2 := by
      rw [map_one,one_apply_eq_self]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (x i)
    simpa only [Function.comp_def,Complex.re_sum,he] using hh
  have hs : Summable (fun i => ‖x i‖^2) := by
    apply summable_of_sum_range_le (c := (g 1).re) (fun i => sq_nonneg _)
    intro i
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => sq_nonneg _)
  have hm : Memℓp (E := fun _ : ℕ => H) x 2 := by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa using hs
  let u : Copies H := ⟨x,hm⟩
  refine ⟨u,ContinuousLinearMap.ext fun a => ?_⟩
  exact tendsto_nhds_unique
    (lp.hasSum_inner (𝕜 := ℂ) u (copiesRep τ a u)).tendsto_sum_nat (h a)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

def MvNTight (hr : MvNProj C r) (f : commutantAlgebra C →L[ℂ] ℂ) : Prop :=
  ∀ (P : ℕ → H →L[ℂ] H) (hP : ∀ i, MvNProj C (P i)),
    (∀ i, r*P i=P i) → (∀ i, P i*P (i+1)=P (i+1)) →
    (∀ x, Tendsto (fun i => P i x) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, (f (hP i).elt).re ≤ ε

theorem mvn_project_state (hp : MvNProj C p) (σ : Rep (commutantAlgebra C) K)
    (z : K) : (vectorFunctional σ z hp.elt).re = ‖σ hp.elt z‖^2 :=
  qv_proj (hp.map σ).sa (hp.map σ).sq z

theorem mvn_unit_support (hp : MvNProj C p) (σ : Rep (commutantAlgebra C) K)
    (z : K) (hz : ‖z‖=1) (he : vectorFunctional σ z hp.elt=1) :
    σ hp.elt z=z := by
  have h₀ := mvn_project_state hp σ z
  rw [he,Complex.one_re] at h₀
  have h := mvn_norm_diff mvn_one (hp.map σ) (one_mul _) z
  rw [one_apply_eq_self,hz,one_pow,← h₀,sub_self] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm

theorem mvn_residual_zero [SeparableSpace H] (hr : MvNProj C r)
    (σ : Rep (commutantAlgebra C) K) (z : K)
    (he : σ hr.elt z=z) (ht : MvNTight hr (vectorFunctional σ z))
    {e : K →L[ℂ] K} (hp : MvNProj (MvNImage σ) e)
    (hs : MvNInvisible σ (commutantAlgebra C).subtype (e z)) : e z=0 := by
  have hc (a) : σ a (e z) = e (σ a z) :=
    DFunLike.congr_fun (commutant_iff.mp hp.mem (σ a) ⟨a,by trivial,rfl⟩).eq.symm z
  refine mvn_vanish_invisible hr hs (by rw [hc,he]) ?_
  intro P hP hR hm hl ε hε
  filter_upwards [ht P hP hR hm hl ε hε] with i hi
  rw [hc]
  rw [mvn_project_state] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) (hp.norm_apply _) 2).trans hi

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [IsClosed (commutantAlgebra C : Set (H →L[ℂ] H))]

theorem mvn_state_norm {f : commutantAlgebra C →L[ℂ] ℂ} (hf : f ∈ states (commutantAlgebra C))
    (ρ : Rep (commutantAlgebra C) K) (w : K) (hw : vectorFunctional ρ w=f) : ‖w‖=1 := by
  have hh := vectorFunctional_norm ρ w
  rw [hw,hf.1] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow,hh])

theorem mvn_normal_of_tight [SeparableSpace H] (hr : MvNProj C r)
    {f : commutantAlgebra C →L[ℂ] ℂ} (hf : f ∈ states (commutantAlgebra C))
    (he : f hr.elt=1) (ht : MvNTight hr f) :
    ∃ y : Copies H, ‖y‖=1 ∧ vectorFunctional (copiesRep (commutantAlgebra C).subtype) y=f := by
  obtain ⟨K,_,_,_,σ,x,hx,_⟩ := cyclic_representation hf
  let τ := (commutantAlgebra C).subtype
  let π := mvnDualRep σ τ
  let z := mvnVec x (0 : H)
  have hπ : vectorFunctional π z=f := by
    rw [← hx]
    apply ContinuousLinearMap.ext
    intro a
    change ⟪x,σ a x⟫_ℂ + ⟪(0:H),τ a 0⟫_ℂ = _
    rw [inner_zero_left,add_zero]
    rfl
  obtain ⟨hp,hq⟩ := mvnDual_proj σ τ
  obtain ⟨P,e,h⟩ := mvn_peeling hp hq z
  have hs := mvn_dual_invisible σ τ (e z) h.singular
  have h₁ := mvn_unit_support hr π z (mvn_state_norm hf _ _ hπ) (by rw [hπ,he])
  have h₂ := mvn_residual_zero hr π z h₁ (by rw [hπ]; exact ht) h.residual hs
  obtain ⟨u,hu⟩ := mvn_peel_sum (σ := σ) (τ := τ) (z := z) (by rfl) h h₂
  obtain ⟨v,hv'⟩ := mvn_sum_vector τ f u (fun a => by rw [← hπ];exact hu a)
  exact ⟨v,mvn_state_norm hf _ _ hv',hv'⟩

end PureSW
end
