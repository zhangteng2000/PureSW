import SWStart.AfterTrace

/-! Use a nontrivial projection to compare vector states on two orthogonal subspaces. -/
noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def evalSign (Z : H →L[ℂ] H) (x : H) (T : H →L[ℂ] H) : ℂ := ⟪Z x,T x⟫_ℂ

def balancedVec (Z : H →L[ℂ] H) : Set H := {x | ⟪Z x,x⟫_ℂ = 0}

theorem evalSign_continuous (Z : H →L[ℂ] H) (x : H) :
    Continuous (fun k : weakBall H => evalSign Z x (ballOp k)) := by
  simpa only [evalSign,Complex.star_def,inner_conj_symm] using (ballOp_continuous x (Z x)).star

theorem sign_scalar (p T : H →L[ℂ] H) (hp : star p = p) (hi : p*p = p)
    (h0 : p ≠ 0) (h1 : p ≠ 1) (ht : Commute T p)
    (h : ∀ x ∈ balancedVec (p+p-1), evalSign (p+p-1) x T = 0) :
    ∃ c : ℂ, T = c • 1 := by
  have hh (x y : H) : ⟪p x,y⟫_ℂ = ⟪x,p y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hp]
  have orth (x y : H) (hx : p x = x) (hy : p y = 0) : ⟪x,y⟫_ℂ = 0 := by
    rw [← hx,hh,hy,inner_zero_right]
  have co (x) : p (T x) = T (p x) := DFunLike.congr_fun ht.eq.symm x
  have cmp (x y : H) (hx : p x = x) (hy : p y = 0) (he : ‖x‖ = ‖y‖) :
      ⟪x,T x⟫_ℂ = ⟪y,T y⟫_ℂ := by
    have he' : (p+p-1) (x+y) = x-y := by
      simp only [sub_apply,add_apply,one_apply_eq_self,map_add,hx,hy,add_zero]
      abel
    have hyx : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm,orth x y hx hy,map_zero]
    have hz : x+y ∈ balancedVec (p+p-1) := by
      change ⟪(p+p-1) (x+y),x+y⟫_ℂ = 0
      rw [he',inner_sub_left,inner_add_right,inner_add_right,orth x y hx hy,hyx,
        inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,he,add_zero,zero_add,sub_self]
    have hty : p (T y) = 0 := by rw [co,hy,map_zero]
    have htx : p (T x) = T x := by rw [co,hx]
    have hyy : ⟪y,T x⟫_ℂ = 0 := by rw [← inner_conj_symm,orth _ _ htx hy,map_zero]
    have hv := h _ hz
    rw [evalSign,he',map_add,inner_sub_left,inner_add_right,inner_add_right,orth _ _ hx hty,
      hyy,add_zero,zero_add,sub_eq_zero] at hv
    exact hv
  have aux (q : H →L[ℂ] H) (hq : q ≠ 0) (hs : q*q = q) :
      ∃ z, ‖z‖ = 1 ∧ q z = z := by
    have hn : ∃ v, q v ≠ 0 := by
      by_contra! h'
      exact hq (ContinuousLinearMap.ext h')
    obtain ⟨v,hv⟩ := hn
    refine ⟨(‖q v‖ : ℂ)⁻¹ • q v,norm_smul_inv_norm (𝕜 := ℂ) hv,?_⟩
    rw [map_smul,← mul_apply_eq_comp,hs]
  obtain ⟨x,hx,hpx⟩ := aux p h0 hi
  obtain ⟨y,hy,hpy'⟩ := aux (1-p) (sub_ne_zero.mpr h1.symm) (by
    rw [sub_mul,mul_sub p,mul_one,hi,sub_self,one_mul,sub_zero])
  have hpy : p y = 0 := by simpa only [sub_apply,one_apply_eq_self,sub_eq_self] using hpy'
  have he := cmp _ _ hpx hpy (hx.trans hy.symm)
  let c := ⟪y,T y⟫_ℂ
  have hdiag (v : H) (hv : p v = v ∨ p v = 0) : ⟪v,T v⟫_ℂ = ⟪v,c • v⟫_ℂ := by
    let w := (‖v‖ : ℂ)⁻¹ • v
    by_cases hn : v = 0
    · rw [hn,map_zero,inner_zero_left,inner_zero_left]
    have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hn
    have hw' : ⟪w,T w⟫_ℂ = c := by
      rcases hv with hv|hv
      · exact cmp _ _ (by unfold w; rw [map_smul,hv]) hpy (hw.trans hy.symm)
      · exact (cmp x w hpx (by unfold w; rw [map_smul,hv,smul_zero]) (hx.trans hw.symm)).symm.trans he
    have hw'' : ⟪w,T w⟫_ℂ = ⟪w,c • w⟫_ℂ := by
      rw [hw',inner_smul_right,inner_self_eq_norm_sq_to_K,hw]; simp
    have hv' : v = (‖v‖ : ℂ) • w :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)) v).symm
    have aux' (d : ℂ) : ⟪d • w,T (d • w)⟫_ℂ = ⟪d • w,c • d • w⟫_ℂ := by
      rw [map_smul,smul_comm c,inner_smul_left w,inner_smul_right w (T w),hw'',
        inner_smul_left w,inner_smul_right w (c • w)]
    rw [hv']
    exact aux' _
  have hsum (v : H) : ⟪v,T v⟫_ℂ = ⟪v,c • v⟫_ℂ := by
    have ha (v w : H) (hv : p v = v) (hw : p w = 0) :
        ⟪v+w,T (v+w)⟫_ℂ = ⟪v+w,c • (v+w)⟫_ℂ := by
      have hwv : ⟪w,v⟫_ℂ = 0 := by rw [← inner_conj_symm,orth v w hv hw,map_zero]
      have ho : ⟪w,T v⟫_ℂ = 0 := by rw [← inner_conj_symm,orth _ _ (by rw [co,hv]) hw,map_zero]
      simp only [map_add,inner_add_left,inner_add_right,orth v (T w) hv (by rw [co,hw,map_zero]),
        ho,hdiag v (Or.inl hv),hdiag w (Or.inr hw),inner_smul_right,orth _ _ hv hw,hwv]
      ring
    simpa only [add_sub_cancel] using ha (p v) (v-p v) (by rw [← mul_apply_eq_comp,hi])
      (by rw [map_sub,← mul_apply_eq_comp p p,hi,sub_self])
  refine ⟨c,?_⟩
  have hh' : T.toLinearMap = (c • (1 : H →L[ℂ] H)).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro v
    change ⟪T v,v⟫_ℂ = ⟪c • v,v⟫_ℂ
    simpa only [inner_conj_symm] using
      congrArg (starRingEnd ℂ) (hsum v)
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hh' v

end PureSW
end



/-! Comparing vector states on the two sides of a projection suffices to detect whether the commutant consists of scalars. -/
noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sign_point {X : Type*} [TopologicalSpace X] [SeparableSpace H]
    [Nonempty X] [BaireSpace X] (π : X → Rep A H)
    (p : H →L[ℂ] H) (hp : star p = p) (hi : p*p = p) (h0 : p ≠ 0) (h1 : p ≠ 1)
    (hcom : ∀ z (T : H →L[ℂ] H), (∀ a, Commute T (π z a)) → Commute T p)
    (hc : ∀ a x, Continuous (fun z => π z a x))
    (hd : ∀ v ∈ balancedVec (p+p-1), ∀ ε : ℝ, 0 < ε →
      Dense (smallCommutant π (evalSign (p+p-1) v) ε)) :
    ∃ z, ScalarCommutant (π z) univ := by
  let Z := p+p-1
  let E := balancedVec Z
  let _ : Nonempty E := ⟨⟨0,by change ⟪Z 0,0⟫_ℂ = 0; rw [inner_zero_right]⟩⟩
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hr (n : ℕ) : 0 < r n :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  let F (k : ℕ × ℕ) := smallCommutant π (evalSign Z (denseSeq E k.1)) (r k.2)
  have ho (k) : IsOpen (F k) := smallCommutant_open π hc _ (evalSign_continuous _ _) _
  have hD (k) : Dense (F k) := hd _ (denseSeq E k.1).property _ (hr _)
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen ho hD).nonempty
  have hb (T : H →L[ℂ] H) (hn : ‖T‖ ≤ 1) (hT : ∀ a, Commute T (π z a)) :
      ∃ c : ℂ, T = c • 1 := by
    apply sign_scalar p T hp hi h0 h1 (hcom z T hT)
    intro v hv
    have hcont : Continuous (fun v : E => evalSign Z v T) :=
      (Z.continuous.comp continuous_subtype_val).inner (T.continuous.comp continuous_subtype_val)
    apply (denseRange_denseSeq E).induction_on (p := fun w => evalSign Z w T = 0)
      (⟨v,hv⟩ : E) (isClosed_eq hcont continuous_const)
    intro i
    by_contra hne
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact (not_lt_of_ge hn'.le) ((mem_iInter.mp hz (i,n)) T hn hT)
  refine ⟨z,fun T ht => ?_⟩
  by_cases h0 : T = 0
  · exact ⟨0,by rw [h0,zero_smul]⟩
  let c : ℂ := (‖T‖ : ℂ)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))
  have htc (a : A) : Commute (c • T) (π z a) := by
    show (c • T) * π z a = π z a * (c • T)
    rw [smul_mul_assoc,mul_smul_comm,(ht a (mem_univ a)).eq]
  have hn : ‖c • T‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℂ) h0).le
  obtain ⟨d,hd'⟩ := hb _ hn htc
  exact ⟨c⁻¹ * d,by rw [← smul_smul,← hd',inv_smul_smul₀ hc0]⟩

end PureSW
end