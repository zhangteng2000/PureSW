import SWStart.BlockBound

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

structure JoinClosed (D : StarSubalgebra ℂ (H →L[ℂ] H)) (G : H → Prop) : Prop where
  zero : G 0
  scale : ∀ {b}, G b → ∀ r : ℝ, G (r • b)
  join : ∀ {s t}, SplitPair s t → s ∈ D → t ∈ D → ∀ {a b}, G a → G b → G (s a+t b)

def dot (x y : H) := RCLike.re ⟪x,y⟫_ℂ
def gain (x y : H) := 2 * dot x y - ‖y‖^2

omit [CompleteSpace H] in
theorem dot_scale (c : ℝ) (x y : H) : dot (c • x) y = c * dot x y := by
  unfold dot
  rw [← Complex.coe_smul,inner_smul_left]
  change ((starRingEnd ℂ) (c:ℂ) * ⟪x,y⟫_ℂ).re = c * (⟪x,y⟫_ℂ).re
  simp

omit [CompleteSpace H] in
theorem dot_symm (x y : H) : dot x y = dot y x := inner_re_symm _ _

omit [CompleteSpace H] in
theorem dot_scale' (c : ℝ) (x y : H) : dot x (c • y) = c * dot x y := by
  rw [dot_symm,dot_scale,dot_symm]

omit [CompleteSpace H] in
theorem norm_real_sq (c : ℝ) (y : H) : ‖c • y‖^2 = c^2*‖y‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

omit [CompleteSpace H] in
theorem gain_bound (x y : H) : gain x y = ‖x‖^2 - ‖x-y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),gain,dot];ring

omit [CompleteSpace H] in
theorem gain_cont (y : H) : Continuous (fun x => gain x y) := by
  simp_rw [gain_bound];fun_prop

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

theorem support_vector (h : JoinClosed D G) (x : H) (hx : x ∉ closure {y | G y}) :
    ∃ b : H, ∃ c : ℝ, ‖b‖^2 ≤ c ∧ c < ‖x‖^2 ∧ dot x b = c ∧
      (∀ y, G y → gain x y ≤ c) ∧
      ∀ v : H, ∀ r : ℝ, (∀ y, G y → gain v y ≤ r) → 2 * dot v b - c ≤ r := by
  let φ (y : H) := StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H y)
  let F := φ '' {y | G y ∧ ‖y‖ ≤ 1}
  let K := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ H) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  have hsub : closure F ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    change InnerProductSpace.toDual ℂ H y ∈ closedBall 0 1
    rwa [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
  have hc := hK.of_isClosed_subset isClosed_closure hsub
  have h0 : φ 0 ∈ closure F := subset_closure ⟨0,⟨h.zero,by simp⟩,rfl⟩
  let f (v : H) (k : WeakDual ℂ H) := (k v).re
  have hf (v : H) : Continuous (f v) := Complex.continuous_re.comp (WeakDual.eval_continuous _)
  have hφ (y v : H) : f v (φ y) = dot v y := dot_symm y v
  obtain ⟨k,hk,hmax⟩ := hc.exists_isMaxOn ⟨_,h0⟩ (hf x).continuousOn
  obtain ⟨w,hw⟩ := (InnerProductSpace.toDual ℂ H).surjective (WeakDual.toStrongDual k)
  have hw' : φ w = k := congrArg (fun t => StrongDual.toWeakDual t) hw
  have hnorm : ‖w‖ ≤ 1 := by
    have he := hsub hk
    change ‖w‖ ≤ 1
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ H),hw]
    exact mem_closedBall_zero_iff.mp he
  let m := f x k
  have hm : 0 ≤ m := by
    have hi : f x (φ 0) ≤ m := hmax h0
    rw [hφ] at hi
    simpa only [dot,inner_zero_right,map_zero] using hi
  have hbound (y) (hy : G y) : gain x y ≤ m^2 := by
    by_cases hne : y = 0
    · simpa only [hne,gain,dot,inner_zero_right,map_zero,norm_zero,zero_pow,ne_eq,
        OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero] using sq_nonneg m
    have hn := norm_pos_iff.mpr hne
    have hy' : φ (‖y‖⁻¹ • y) ∈ closure F := subset_closure ⟨_,⟨h.scale hy _,
      by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩,rfl⟩
    have hi : f x (φ (‖y‖⁻¹ • y)) ≤ m := hmax hy'
    rw [hφ,dot_scale',inv_mul_le_iff₀ hn] at hi
    unfold gain
    nlinarith only [hi,sq_nonneg (m-‖y‖)]
  have hold (v : H) (r : ℝ) (hr : ∀ y, G y → gain v y ≤ r) :
      2 * dot v (m • w) - m^2 ≤ r := by
    have hh : closure F ⊆ {k | 2*(m*f v k) - m^2 ≤ r} := by
      refine closure_minimal ?_ (isClosed_le ((continuous_const.mul
        (continuous_const.mul (hf v))).sub continuous_const) continuous_const)
      rintro _ ⟨y,⟨hy,hn⟩,rfl⟩
      change 2*(m*f v (φ y))-m^2 ≤ r
      rw [hφ]
      have hi := hr _ (h.scale hy m)
      rw [gain,dot_scale',norm_real_sq] at hi
      nlinarith only [hi,mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (norm_nonneg _) hn) (sq_nonneg m)]
    rw [dot_scale',← hφ,hw']
    exact hh hk
  refine ⟨m • w,m^2,?_,?_,?_,hbound,hold⟩
  · rw [norm_real_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)
  · rw [Metric.mem_closure_iff] at hx
    push Not at hx
    obtain ⟨ε,hε,he⟩ := hx
    have hi := hold x (‖x‖^2-ε^2) (fun y hy => by
      rw [gain_bound];exact sub_le_sub_left (pow_le_pow_left₀ hε.le (by simpa only [dist_eq_norm] using he y hy) 2) _)
    rw [dot_scale',← hφ,hw'] at hi
    change 2*(m*m)-m^2 ≤ _ at hi
    nlinarith
  · rw [dot_scale',← hφ,hw',sq]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : StarSubalgebra ℂ (H →L[ℂ] H)} {G : H → Prop}

theorem graph_inverse (hD : IsClosed (D : Set (H →L[ℂ] H))) {z : H →L[ℂ] H} (hz : z ∈ D) :
    ∃ c ∈ D, ‖c‖ ≤ 1 ∧ star c = c ∧ c*(1+star z*z) = 1 ∧ 1-c = c*star z*z := by
  let _ : IsClosed (D : Set (H →L[ℂ] H)) := hD
  obtain ⟨c,hc,_,he⟩ := resolvent_cut (⟨z,hz⟩ : D)
  have hh : 1-(c : H →L[ℂ] H) = (c : H →L[ℂ] H)*star z*z :=
    congrArg Subtype.val he
  have hl : (c : H →L[ℂ] H)*(1+star z*z) = 1 := by
    rw [mul_add,mul_one,← mul_assoc,← hh,add_sub_cancel]
  have hr := congrArg star hl
  rw [star_mul,star_add,star_mul,star_star,star_one] at hr
  refine ⟨c,c.property,hc,?_,hl,hh⟩
  calc
    _ = ((c : H →L[ℂ] H)*(1+star z*z))*star (c : H →L[ℂ] H) := by rw [hl,one_mul]
    _ = _ := by rw [mul_assoc,hr,mul_one]

theorem graph_split {s t z c : H →L[ℂ] H} (h : SplitPair s t) (hs : s ∈ D) (ht : t ∈ D)
    (hz : z ∈ D) (hc : c ∈ D) (hc' : star c = c) (he : c*(1+star z*z) = 1) :
    ∃ U ∈ D, star U = U ∧ U*U = 1 ∧
      ∀ x, U (s x) = s (c x + c x - x) + t (z (c x) + z (c x)) := by
  let d := s+t*z
  have hd : d ∈ D := D.add_mem hs (D.mul_mem ht hz)
  have hd' : star d ∈ D := star_mem hd
  have hd₁ : star d*s = 1 := by
    unfold d
    rw [star_add,star_mul,add_mul,h.left,mul_assoc,split_rev h,mul_zero,add_zero]
  have hd₂ : star d*d = 1+star z*z := by
    have hh : star d*t = star z := by
      unfold d
      rw [star_add,star_mul,add_mul,h.orth,mul_assoc,h.right,mul_one,zero_add]
    calc
      _ = star d*s+star d*(t*z) := mul_add _ _ _
      _ = _ := by rw [hd₁,← mul_assoc,hh]
  let p := d*c*star d
  have hp : p ∈ D := D.mul_mem (D.mul_mem hd hc) hd'
  have hi : p*p = p := by
    unfold p
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (star d) d,hd₂,mul_assoc d c,he,mul_one]
  have hps : star p = p := by unfold p;rw [star_mul,star_mul,star_star,hc',← mul_assoc]
  have h₁ : p*s = d*c := by unfold p;rw [mul_assoc,hd₁,mul_one]
  refine ⟨p+p-1,D.sub_mem (D.add_mem hp hp) D.one_mem,
    by rw [star_sub,star_add,hps,star_one],?_,?_⟩
  · simp only [sub_mul,add_mul,mul_sub,mul_add,mul_one,one_mul,hi]
    abel
  · intro x
    rw [← mul_apply_eq_comp,sub_mul,add_mul,h₁,one_mul]
    simp only [d,sub_apply,add_apply,mul_apply_eq_comp,map_sub,map_add]
    abel

theorem gain_split {s t : H →L[ℂ] H} (h : SplitPair s t) (a b u v : H) :
    gain (s a+t b) (s u+t v) = gain a u + gain b v := by
  simp only [gain,dot,ortho_inner h.left h.right h.orth,map_add,ortho_norm h.left h.right h.orth]
  ring

theorem gain_graph (hD : IsClosed (D : Set (H →L[ℂ] H))) (hw : Wide D)
    (h : JoinClosed D G) (x : H) {r : ℝ} (hx : ∀ b, G b → gain x b ≤ r)
    {z : H →L[ℂ] H} (hz : z ∈ D) :
    ∃ c ∈ D, ‖c‖ ≤ 1 ∧ 1-c = c*star z*z ∧
      ∀ u v, G u → G v → gain (c x+c x-x) u + gain (z (c x)+z (c x)) v ≤ r := by
  obtain ⟨c,hc,hn,hcs,he,hd⟩ := graph_inverse hD hz
  obtain ⟨s,t,hs,hm,hk,hl⟩ := hw
  refine ⟨c,hc,hn,hd,?_⟩
  intro u v hu hv
  let a := c x+c x-x
  let b := z (c x)+z (c x)
  let d := 2 * Real.sqrt (‖u‖^2+‖v‖^2)
  have ht : Tendsto (fun n => r + d * ‖s n x-x‖) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r) |>.add
      ((tendsto_const_nhds (x := d)).mul (((hl x).sub (tendsto_const_nhds (x := x))).norm)))
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  obtain ⟨U,hU,hus,hui,hux⟩ := graph_split (hs n) (hm n) (hk n) hz hc hcs he
  have h' : SplitPair (U*s n) (U*t n) := by
    constructor
    · rw [star_mul,hus,← mul_assoc,mul_assoc _ U U,hui,mul_one,(hs n).left]
    · rw [star_mul,hus,← mul_assoc,mul_assoc _ U U,hui,mul_one,(hs n).right]
    · rw [star_mul,hus,← mul_assoc,mul_assoc _ U U,hui,mul_one,(hs n).orth]
    · rw [star_mul,star_mul,hus,← mul_assoc,← mul_assoc,← add_mul,mul_assoc U,mul_assoc U,
        ← mul_add,(hs n).total,mul_one,hui]
  let y := (U*s n) u+(U*t n) v
  have hy := hx y (h.join h' (D.mul_mem hU (hm n)) (D.mul_mem hU (hk n)) hu hv)
  have hg : gain (s n x) y = gain a u + gain b v := by
    unfold y
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← map_add,gain,dot,← hus,← adj_pair,hux,
      iso_norm_apply (show star (star U)*star U = 1 by rw [hus,hus,hui])]
    exact gain_split (hs n) a b u v
  have he' : d = 2*‖y‖ := by
    unfold d y
    rw [← ortho_norm h'.left h'.right h'.orth,Real.sqrt_sq (norm_nonneg _)]
  rw [← hg,he']
  have hb : dot (s n x) y - dot x y ≤ ‖s n x-x‖ * ‖y‖ := by
    unfold dot
    rw [← map_sub,← inner_sub_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  unfold gain at *
  linarith only [hy,hb]

end PureSW
end