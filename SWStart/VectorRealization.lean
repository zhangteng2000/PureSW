import SWStart.SeparatingFactor

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem peak_contraction (S : Set (H →L[ℂ] H)) (y z : H) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ (∀ a ∈ S, Commute T a) ∧
      ∀ U : H →L[ℂ] H, ‖U‖ ≤ 1 → (∀ a ∈ S, Commute U a) →
        (⟪U y,z⟫_ℂ).re ≤ (⟪T y,z⟫_ℂ).re := by
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  have hc := (centralizerBall_closed S).isCompact
  obtain ⟨k,hk⟩ := ballOp_surj (0 : H →L[ℂ] H) (by simp)
  have hn : k ∈ centralizerBall S := fun a _ => by rw [hk];exact Commute.zero_left _
  obtain ⟨j,hj,hm⟩ := hc.exists_isMaxOn ⟨k,hn⟩
    (Complex.continuous_re.comp (ballOp_continuous y z)).continuousOn
  refine ⟨_,ballOp_le j,hj,fun U hu hh => ?_⟩
  obtain ⟨i,rfl⟩ := ballOp_surj U hu
  exact hm (show i ∈ centralizerBall S from hh)

theorem defect_energy {T S : H →L[ℂ] H} (h : star T*T+star S*S = 1) (x : H) :
    ‖T x‖^2 + ‖S x‖^2 = ‖x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ),adj_pair T,adj_pair S,← mul_apply_eq_comp,
    ← mul_apply_eq_comp (star S),← map_add,← inner_add_right,← add_apply,h,one_apply_eq_self]

theorem defect_test_bound {T S U : H →L[ℂ] H}
    (h : star T*T+star S*S = 1) (hu : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖T + (t : ℂ) • (U*S)‖ ≤ 1+t^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [add_apply,smul_apply,mul_apply_eq_comp]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_of_nonneg ht.le]
  have hh := (U.le_opNorm (S x)).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hh ht.le) _).trans ?_
  have he := defect_energy h x
  have hs : (‖T x‖ + t*‖S x‖)^2 ≤ (1+t^2)*‖x‖^2 := by
    rw [← he]
    nlinarith only [sq_nonneg (‖S x‖ - t*‖T x‖)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t^2),sq_nonneg t])
    (sq_nonneg _))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem peak_isometric (π : Rep A H) (y z : H)
    (hz : ∀ v : H, v ≠ 0 → ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧
      (∀ a, Commute U (π a)) ∧ 0 < (⟪U v,z⟫_ℂ).re)
    {T : H →L[ℂ] H} (hn : ‖T‖ ≤ 1) (hc : ∀ a, Commute T (π a))
    (hmax : ∀ W : H →L[ℂ] H, ‖W‖ ≤ 1 → (∀ a, Commute W (π a)) →
      (⟪W y,z⟫_ℂ).re ≤ (⟪T y,z⟫_ℂ).re) :
    star T (T y) = y := by
  obtain ⟨S,hS,hc'⟩ := defect_intertwiner (π := π) (ρ := π) (T := T)
    (fun a => (hc a).eq.symm) hn
  have h0 : S y = 0 := by
    by_contra he
    obtain ⟨U,hu,hU,hpos⟩ := hz (S y) he
    let c := (⟪T y,z⟫_ℂ).re
    let d := (⟪U (S y),z⟫_ℂ).re
    have hh (t : ℝ) (ht : 0 < t) : d ≤ t * c := by
      have hp : 0 < 1+t^2 := by positivity
      let W := (((1+t^2 : ℝ) : ℂ))⁻¹ • (T + (t : ℂ) • (U*S))
      have hw : ‖W‖ ≤ 1 := by
        unfold W
        rw [norm_smul,norm_inv,Complex.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
        exact defect_test_bound hS hu ht
      have hw' (a) : Commute W (π a) :=
        ((hc a).add_left (((hU a).mul_left (hc' a)).smul_left _)).smul_left _
      have h := hmax W hw hw'
      have heq : W y = ((1+t^2)⁻¹:ℝ) • (T y + t • U (S y)) := by
        simp only [W,smul_apply,add_apply,mul_apply_eq_comp,Complex.coe_smul,
          ← Complex.ofReal_inv]
      have hs (r : ℝ) (u : H) : (⟪r • u,z⟫_ℂ).re = r * (⟪u,z⟫_ℂ).re := by
        rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rw [heq,hs] at h
      have hn' : (1+t^2)⁻¹ * (c + t*d) ≤ c := by
        simpa only [inner_add_left,Complex.add_re,hs,c,d] using h
      rw [inv_mul_le_iff₀ hp] at hn'
      exact le_of_mul_le_mul_left (by nlinarith only [hn']) ht
    have hc0 : 0 ≤ c := by
      have h := hmax 0 (by simp) (fun _ => Commute.zero_left _)
      simpa only [zero_apply,inner_zero_left,Complex.zero_re] using h
    have hd : 0 < d := hpos
    have h := hh (d/(c+1)) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c+1)] at h
    linarith
  have h := DFunLike.congr_fun hS y
  rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,h0,map_zero,add_zero,one_apply_eq_self] at h
  exact h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dense_commuting_orbit {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    {v : H} (hv : ∀ T ∈ commutantAlgebra C, T v = 0 → T = 0) :
    DenseRange (fun a : commutantAlgebra (commutantAlgebra C) => a.val v) := by
  let D := commutantAlgebra (commutantAlgebra C)
  let _ : IsClosed (D : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let π : Rep D H := D.subtype
  let T := LinearMap.range (cyclicMap π v)
  let K := T.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure T).completeSpace_coe
  have hk (a : D) : MapsTo (π a) (K : Set H) (K : Set H) := by
    have hm : MapsTo (π a) (T : Set H) (T : Set H) := by
      rintro _ ⟨b,rfl⟩
      refine ⟨a*b,?_⟩
      change π (a*b) v = π a (π b v)
      rw [map_mul,mul_apply_eq_comp]
    exact hm.closure (π a).continuous
  have hv' : v ∈ K := by
    apply T.le_topologicalClosure
    refine ⟨1,?_⟩
    change π 1 v = _
    rw [map_one,one_apply_eq_self]
  have hcom (a : D) : Commute K.starProjection (π a) := by
    apply ContinuousLinearMap.ext
    intro z
    change K.starProjection (π a z) = π a (K.starProjection z)
    apply Submodule.eq_starProjection_of_mem_orthogonal (hk a (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    have ht := (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal z) _ (hk (star a) hy)
    rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  have hm : 1-K.starProjection ∈ commutantAlgebra C := by
    apply commutant_iff.mpr
    intro a ha
    have hd : a ∈ D := commutant_iff.mpr (fun b hb => (commutant_iff.mp hb a ha).symm)
    exact (Commute.one_left _).sub_left (hcom ⟨a,hd⟩)
  have hh := hv (1-K.starProjection) hm (by
    rw [sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr hv',sub_self])
  intro z
  change z ∈ (K : Set H)
  apply Submodule.starProjection_eq_self_iff.mp
  exact DFunLike.congr_fun (sub_eq_zero.mp hh).symm z

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem detect_coordinate {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    {v : H} (hv : ∀ T ∈ commutantAlgebra C, T v = 0 → T = 0)
    (y : Copies H) (hy : y ≠ 0) :
    ∃ U : Copies H →L[ℂ] Copies H, ‖U‖ ≤ 1 ∧
      (∀ a ∈ commutantAlgebra C, Commute U (repeatOp a)) ∧ 0 < (⟪U y,slot 0 v⟫_ℂ).re := by
  have h : ∃ i : ℕ, y i ≠ 0 := by
    by_contra! h
    apply hy
    exact lp.ext (funext fun i => h i)
  obtain ⟨i,hi⟩ := h
  have hpos : 0 < (⟪y i,y i⟫_ℂ).re := by
    change 0 < RCLike.re (⟪y i,y i⟫_ℂ)
    rw [inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hi)
  have ho : IsOpen {x : H | 0 < (⟪y i,x⟫_ℂ).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.inner (𝕜 := ℂ) continuous_id))
  obtain ⟨_,hp,a,rfl⟩ := _root_.mem_closure_iff.mp (dense_commuting_orbit hv (y i)) _ ho hpos
  let U := blockUnit i * repeatOp a.val
  have hc (b) (hb : b ∈ commutantAlgebra C) : Commute U (repeatOp b) :=
    (block_commute i b).mul_left ((commutant_iff.mp a.property _ hb).map (diagonalEmbed H))
  have hU : 0 < (⟪star U y,slot 0 v⟫_ℂ).re := by
    rw [adj_pair,star_star]
    change 0 < (⟪y,(blockUnit i * repeatOp a.val : Copies H →L[ℂ] Copies H) (slot 0 v)⟫_ℂ).re
    rw [mul_apply_eq_comp,repeat_slot,block_apply,slot_eq 0,lp.coeFn_single,Pi.single_eq_same,
      ← Complex.conj_re,inner_conj_symm,slot_inner,← Complex.conj_re,inner_conj_symm]
    exact hp
  let t := (‖star U‖+1)⁻¹
  have ht : 0 < t := by unfold t;positivity
  refine ⟨(t : ℂ) • star U,?_,?_,?_⟩
  · rw [norm_smul,Complex.norm_of_nonneg ht.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖star U‖+1)).mpr (by linarith)
  · intro b hb
    apply Commute.smul_left
    have h := congrArg star (hc _ (star_mem hb)).eq
    change star (U * diagonalEmbed H (star b)) = star (diagonalEmbed H (star b) * U) at h
    rw [star_mul U,star_mul (diagonalEmbed H (star b)) U,map_star,star_star] at h
    exact h.symm
  · rw [smul_apply,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos ht hU

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projection_contracts {q : H →L[ℂ] H} (hs : star q = q) (hh : q*q = q) : ‖q‖ ≤ 1 := by
  have hn : ‖star q*q‖ = ‖q‖*‖q‖ := by rw [CStarRing.norm_star_mul_self]
  rw [hs,hh] at hn
  nlinarith [norm_nonneg q]

theorem initial_cut (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    let q := blockUnit (H := H) 0
    star q = q ∧ ‖q‖ ≤ 1 ∧ ∀ v, q (slot 0 v) = slot 0 v := by
  intro q
  have hs : star q = q := by
    simp only [q,blockUnit,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have he (v : H) : q (slot 0 v) = slot 0 v := by
    rw [show q = blockUnit 0 from rfl,block_apply,slot_eq 0 v,lp.coeFn_single,Pi.single_eq_same]
    rfl
  have hh : q*q = q := by
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp,show q x = slot 0 (x 0) from block_apply 0 x,he]
  exact ⟨hs,projection_contracts hs hh,he⟩

/- If the commutant has a separating vector, every vector functional on its countable amplification is represented by a vector in the original space. -/
set_option maxHeartbeats 500000 in
theorem realize_amplified {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : SeparatingUnit (commutantAlgebra C)) (y : Copies H) :
    ∃ u : H, ‖u‖ = ‖y‖ ∧ ∀ a ∈ commutantAlgebra C,
      ⟪u,a u⟫_ℂ = ⟪y,repeatOp a y⟫_ℂ := by
  obtain ⟨v,_,hv⟩ := h
  let R := commutantAlgebra C
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := Set.isClosed_centralizer _
  let π : Rep R (Copies H) := copiesRep R.subtype
  let z := slot 0 v
  let q := blockUnit (H := H) 0
  obtain ⟨hs,hq,hv'⟩ := initial_cut H
  obtain ⟨L,hl,hc,hm⟩ := peak_contraction (range π) y z
  let T := q * L
  have ht : ‖T‖ ≤ 1 := (norm_mul_le q L).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hl)
  have hct (a) : Commute T (π a) :=
    (block_commute 0 a.val).mul_left (hc _ (mem_range_self a))
  have hi : star T (T y) = y := by
    apply peak_isometric π y z _ ht hct
    · intro W hw hW
      have heq : ⟪T y,z⟫_ℂ = ⟪L y,z⟫_ℂ := by
        unfold T q z
        rw [mul_apply_eq_comp,adj_pair,hs,hv']
      rw [heq]
      apply hm W hw
      rintro _ ⟨a,rfl⟩
      exact hW a
    · intro t ht'
      obtain ⟨U,hu,hc',hp⟩ := detect_coordinate hv t ht'
      exact ⟨U,hu,fun a => hc' _ a.property,hp⟩
  let u := L y 0
  have he : T y = slot 0 u := block_apply 0 (L y)
  have hh (a) (ha : a ∈ R) : ⟪T y,repeatOp a (T y)⟫_ℂ = ⟪y,repeatOp a y⟫_ℂ := by
    have hs' : star T*repeatOp a = repeatOp a*star T :=
      intertwine_star (π := π) (σ := π) (s := T) (fun b => (hct b).eq.symm) ⟨a,ha⟩
    rw [adj_pair T,← mul_apply_eq_comp (star T),hs',mul_apply_eq_comp,hi]
  refine ⟨u,?_,fun a ha => ?_⟩
  · have hn : ‖T y‖^2 = ‖y‖^2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),adj_pair T,hi,inner_self_eq_norm_sq]
    rw [he,(slot 0).norm_map] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  · rw [← hh a ha,he,repeat_slot,slot_inner,slot_eq 0 (a u),lp.coeFn_single,Pi.single_eq_same]

end PureSW
end