import SWStart.Homogeneity

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def alongNat : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance alongNat_ne : alongNat.NeBot :=
  inferInstanceAs (NeBot (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ))

theorem weak_limit_maps (F : ℕ → A → H →L[ℂ] H)
    (hn : ∀ n a, ‖F n a‖ ≤ ‖a‖)
    (ha : ∀ n a b, F n (a+b) = F n a+F n b)
    (hs : ∀ n (c : ℂ) a, F n (c • a) = c • F n a) :
    ∃ f : A →L[ℂ] (H →L[ℂ] H), ‖f‖ ≤ 1 ∧
      ∀ a x y, Tendsto (fun n => ⟪x,F n a y⟫_ℂ) alongNat (𝓝 ⟪x,f a y⟫_ℂ) := by
  have hball (n : ℕ) (a : A) : ∃ k : weakBall H, ((‖a‖+1 : ℝ) : ℂ) • ballOp k = F n a := by
    let r := ‖a‖ + 1
    have hr : 0 < r := by unfold r; positivity
    have hm : ‖(r : ℂ)⁻¹ • F n a‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Complex.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
      exact (hn n a).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨k,hk⟩ := ballOp_surj _ hm
    refine ⟨k,?_⟩
    rw [hk]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') _
  choose p hp using hball
  let _ : CompactSpace (weakBall H) := isCompact_iff_compactSpace.mp weakBall_compact
  obtain ⟨q,_,hl⟩ := (isCompact_univ (X := Fields A H)).ultrafilter_le_nhds
    (Ultrafilter.map p (Ultrafilter.of atTop)) (by simp)
  have hl' : Tendsto p alongNat (𝓝 q) := by rwa [Ultrafilter.coe_map] at hl
  have ht (a : A) (x y : H) :
      Tendsto (fun n => ⟪x,F n a y⟫_ℂ) alongNat (𝓝 ⟪x,fieldOp q a y⟫_ℂ) := by
    exact (((fieldOp_cont a y x).tendsto q).comp hl').congr' (Eventually.of_forall
      (fun n => by change ⟪x,fieldOp (p n) a y⟫_ℂ = _; rw [fieldOp,hp]))
  let g : A →ₗ[ℂ] (H →L[ℂ] H) := {
    toFun := fieldOp q
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_left ℂ
      intro x
      rw [add_apply,inner_add_right]
      apply tendsto_nhds_unique (ht (a+b) x y)
      exact ((ht a x y).add (ht b x y)).congr' (Eventually.of_forall
        (fun n => by simp only [ha,add_apply,inner_add_right]))
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_left ℂ
      intro x
      rw [RingHom.id_apply,smul_apply,inner_smul_right]
      apply tendsto_nhds_unique (ht (c • a) x y)
      exact ((ht a x y).const_mul c).congr' (Eventually.of_forall
        (fun n => by simp only [hs,smul_apply,inner_smul_right])) }
  have hg (a : A) : ‖g a‖ ≤ 1*‖a‖ := by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    let v := g a y
    have hh : ‖⟪v,v⟫_ℂ‖ ≤ ‖v‖*(‖a‖*‖y‖) := by
      apply le_of_tendsto (ht a v y).norm
      filter_upwards with n
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((F n a).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hn n a) (norm_nonneg _)))
        (norm_nonneg _))
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hh
    change ‖v‖ ≤ _
    nlinarith [norm_nonneg v,mul_nonneg (norm_nonneg a) (norm_nonneg y)]
  exact ⟨g.mkContinuous 1 hg,g.mkContinuous_norm_le zero_le_one hg,ht⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

def ShiftGeneration (S : Set (H →L[ℂ] H)) : Prop :=
  ∃ w ∈ commutantAlgebra (B.map τ), star w*w = 1 ∧ w*star w ∈ S ∧
    (∀ T ∈ S, w*T*star w ∈ S) ∧
    ∀ X : H →L[ℂ] H, (∀ T ∈ S, Commute T X) → Commute w X → Commute (star w) X →
      DoubleCommutes (B.map τ) X

theorem shifted_mean {S : Set (H →L[ℂ] H)} (hs : ShiftGeneration B τ S)
    (F : A →L[ℂ] (H →L[ℂ] H)) (hn : ∀ a, ‖F a‖ ≤ ‖a‖)
    (he : ∀ b ∈ B, F b = τ b) (hc : ∀ a, ∀ T ∈ S, Commute T (F a)) :
    HasRetraction B τ := by
  obtain ⟨w,hw,hi,hp,hg,hd⟩ := hs
  let G (n : ℕ) (a : A) := star (w^n)*F a*w^n
  have hG (n : ℕ) (a : A) : ‖G n a‖ ≤ ‖a‖ := by
    have hv : ‖w^n‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      rw [iso_norm_apply (iso_power hi n),one_mul]
    unfold G
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (hn a)
  have step (n : ℕ) (a : A) : star w*G n a*w = G (n+1) a := by
    simp only [G,pow_succ,star_mul,mul_assoc]
  have hmem (n : ℕ) (a : A) (T) (ht : T ∈ S) : Commute T (G n a) := by
    induction n generalizing T with
    | zero => simpa only [G,pow_zero,star_one,one_mul,mul_one] using hc a T ht
    | succ n ih =>
      rw [← step]
      have h := congrArg (fun U => star w*U*w) (ih _ (hg T ht)).eq
      change T*(star w*G n a*w) = star w*G n a*w*T
      simpa only [mul_assoc,← mul_assoc (star w) w,hi,one_mul,mul_one] using h
  let r (n : ℕ) : ℂ := ((n:ℂ)+1)⁻¹
  have hr (n : ℕ) : ‖r n‖ = 1/((n:ℝ)+1) := by
    have e : r n = (((n:ℝ)+1 : ℝ) : ℂ)⁻¹ := by unfold r;push_cast;rfl
    rw [e,norm_inv,Complex.norm_of_nonneg (by positivity),one_div]
  let L (n : ℕ) (a : A) := r n • ∑ i ∈ Finset.range (n+1), G i a
  have hL (n : ℕ) (a : A) : ‖L n a‖ ≤ ‖a‖ := by
    unfold L
    rw [norm_smul,hr,one_div,inv_mul_le_iff₀ (by positivity)]
    apply (norm_sum_le_of_le _ (fun i _ => hG i a)).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hA (n : ℕ) (a b : A) : L n (a+b) = L n a + L n b := by
    simp only [L,G,map_add,mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  have hS (n : ℕ) (c : ℂ) (a : A) : L n (c • a) = c • L n a := by
    simp only [L,G,map_smul,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum]
    rw [smul_comm]
  obtain ⟨f,hf,ht⟩ := weak_limit_maps L hL hA hS
  refine ⟨f,hf,?_,?_⟩
  · intro b hb
    have he' (i : ℕ) : G i b = τ b := by
      have hh : Commute (w^i) (τ b) :=
        (commutant_iff.mp hw _ ⟨b,hb,rfl⟩).pow_left i
      unfold G
      rw [he b hb,mul_assoc,← hh.eq,← mul_assoc,iso_power hi,one_mul]
    have he'' (n : ℕ) : L n b = τ b := by
      unfold L r
      simp only [he',Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,
        Nat.cast_add,Nat.cast_one]
      rw [smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),one_smul]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact tendsto_nhds_unique (ht b x y) (by simpa only [he''] using
      (tendsto_const_nhds (x := ⟪x,τ b y⟫_ℂ) (f := alongNat)))
  intro a
  have hcomm (T) (hT : T ∈ S) : Commute T (f a) := by
    have hh (n : ℕ) : Commute T (L n a) :=
      (Commute.sum_right _ _ _ (fun i _ => hmem i a T hT)).smul_right _
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← star_star T,← adj_pair,star_star]
    refine tendsto_nhds_unique (ht a (star T x) y) ((ht a x (T y)).congr' ?_)
    filter_upwards with n
    rw [adj_pair,star_star,← mul_apply_eq_comp,(hh n).eq.symm,mul_apply_eq_comp]
  have hfix : star w*f a*w = f a := by
    have err (n : ℕ) : star w*L n a*w-L n a = r n • (G (n+1) a-G 0 a) := by
      simp only [L,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
        ← smul_sub,← Finset.sum_sub_distrib,step]
      rw [Finset.sum_range_sub (fun i => G i a)]
    have hz : Tendsto (fun n => star w*L n a*w-L n a) alongNat (𝓝 0) := by
      apply Tendsto.mono_left _ (Ultrafilter.of_le (atTop : Filter ℕ))
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖a‖+‖a‖)
      rw [zero_mul] at hl
      apply squeeze_zero (fun _ => norm_nonneg _) _ hl
      intro n
      rw [err,norm_smul,hr]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hG _ a) (hG _ a))) (by positivity)
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair]
    have hh := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ)
      (((show Continuous (fun T : H →L[ℂ] H => T y) from
        continuous_id.clm_apply continuous_const).tendsto 0).comp hz)
    simp only [Function.comp_apply,zero_apply,inner_zero_right] at hh
    have ht' := hh.add (ht a x y)
    rw [zero_add] at ht'
    exact tendsto_nhds_unique (ht a (w x) (w y)) (ht'.congr' (Eventually.of_forall fun n => by
      rw [sub_apply,inner_sub_right,sub_add_cancel,mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair]))
  apply hd _ hcomm
  · change w*f a = f a*w
    calc
      _ = w*(star w*f a*w) := by rw [hfix]
      _ = _ := by rw [← mul_assoc,← mul_assoc,(hcomm _ hp).eq,mul_assoc,mul_assoc,hi,mul_one]
  · change star w*f a = f a*star w
    calc
      _ = (star w*f a*w)*star w := by
        rw [mul_assoc (star w*f a),mul_assoc,← (hcomm _ hp).eq,← mul_assoc,← mul_assoc,hi,one_mul]
      _ = _ := by rw [hfix]

end PureSW
end