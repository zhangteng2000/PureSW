import SWStart.Amplification

/-! Two isometries generate finite decompositions of any length and a coordinate system for countable amplification. -/
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {R : Type*} [CStarAlgebra R]

structure SplitPair (u w : R) : Prop where
  left : star u * u = 1
  right : star w * w = 1
  orth : star u * w = 0
  total : u * star u + w * star w = 1

variable {u w : R}

theorem split_cancel (h : SplitPair u w) {x y : R}
    (hx : x * u = y * u) (hy : x * w = y * w) : x = y := by
  calc
    x = x * (u * star u + w * star w) := by rw [h.total,mul_one]
    _ = y * (u * star u + w * star w) := by
      simp only [mul_add,← mul_assoc,hx,hy]
    _ = y := by rw [h.total,mul_one]

theorem split_rev (h : SplitPair u w) : star w * u = 0 := by
  simpa only [star_mul,star_star,star_zero] using congrArg star h.orth

theorem split_prepend (h : SplitPair u w) {n : ℕ} {v : Fin n → R}
    (hv : IsoPartition v) :
    IsoPartition (Fin.cons u (fun i => w * v i) : Fin (n+1) → R) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using h.left
    · simp only [Fin.cons_succ,star_mul,← mul_assoc]
      rw [mul_assoc _ (star w),h.right,mul_one,hv.iso]
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j
      simp only [Fin.cons_zero,Fin.cons_succ,← mul_assoc,h.orth,zero_mul]
    · refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
      · simp only [Fin.cons_zero,Fin.cons_succ,star_mul,mul_assoc,split_rev h,mul_zero]
      · simp only [Fin.cons_succ,star_mul,← mul_assoc]
        rw [mul_assoc _ (star w),h.right,mul_one,hv.orth a b (fun e => hab (congrArg _ e))]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,star_mul]
    have he : (∑ i, w * v i * (star (v i) * star w)) =
        w * (∑ i, v i * star (v i)) * star w := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [he,hv.total,mul_one,h.total]

theorem shift_prefix (h : SplitPair u w) (P : R → Prop) (h1 : P 1)
    (hu : P u) (hw : ∀ t, P t → P (w*t)) (n : ℕ) :
    ∃ v : Fin (n+1) → R, IsoPartition v ∧ (∀ i, P (v i)) ∧
      ∀ j < n, ∃ i, v i = w^j*u := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,⟨fun _ => by simp,fun i j hij =>
      (hij (Fin.ext (by omega))).elim,by simp⟩,fun _ => h1,fun j hj =>
      (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨v,hv,hc,hp⟩ := ih
    refine ⟨_,split_prepend h hv,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hu
      · simpa only [Fin.cons_succ] using hw _ (hc j)
    · intro j hj
      cases j with
      | zero => exact ⟨0,by simp⟩
      | succ j =>
        obtain ⟨i,hi⟩ := hp j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨i.succ,by simp only [Fin.cons_succ,hi,pow_succ',mul_assoc]⟩

theorem iso_power {v : R} (hv : star v * v = 1) (n : ℕ) :
    star (v^n) * v^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,star_mul,mul_assoc,← mul_assoc (star (v^n)),ih,one_mul,hv]

theorem shift_tail (h : SplitPair u w) {T : R} (hz : ∀ i : ℕ, T * (w^i * u) = 0)
    (n : ℕ) : T * w^n * star (w^n) = T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : T * w^n * w * star w = T * w^n := by
      have hz' : T * w^n * u = 0 := by rw [mul_assoc,hz]
      calc
        _ = T * w^n * u * star u + T * w^n * w * star w := by rw [hz',zero_mul,zero_add]
        _ = T * w^n * (u * star u + w * star w) := by simp only [mul_add,mul_assoc]
        _ = _ := by rw [h.total,mul_one]
    rw [pow_succ,star_mul,← mul_assoc,← mul_assoc,he,ih]

def widen (s u : R) : R := 1 - s * star s + s * u * star s

theorem split_widen (h : SplitPair u w) {s : R} (hs : star s * s = 1) :
    SplitPair (widen s u) (s*w) := by
  let p := 1 - s * star s
  have lp : p * s = 0 := by dsimp [p]; rw [sub_mul,one_mul,mul_assoc,hs,mul_one,sub_self]
  have rp : star s * p = 0 := by
    dsimp [p]; rw [mul_sub,mul_one,← mul_assoc,hs,one_mul,sub_self]
  have pp : p * p = p := by
    calc
      p * p = p * (1 - s * star s) := rfl
      _ = p := by rw [mul_sub,mul_one,← mul_assoc,lp,zero_mul,sub_zero]
  have sp : star p = p := by simp [p,star_mul]
  have eq (a b : R) :
      (p+s*a*star s)*(p+s*b*star s) = p + s*(a*b)*star s := by
    have e : star s * (s * (b * star s)) = b * star s := by rw [← mul_assoc,hs,one_mul]
    have z : p * (s * (b * star s)) = 0 := by rw [← mul_assoc,lp,zero_mul]
    simp only [add_mul,mul_add,mul_assoc,pp,e,z,rp,mul_zero,zero_add,add_zero]
  have st : star (widen s u) = p + s * star u * star s := by
    change star (p + s*u*star s) = _
    rw [star_add,sp,star_mul,star_star,star_mul,mul_assoc]
  constructor
  · rw [st]
    change (p+_)*(p+s*u*star s) = 1
    rw [eq,h.left,mul_one]
    exact sub_add_cancel _ _
  · rw [star_mul,mul_assoc,← mul_assoc (star s),hs,one_mul,h.right]
  · rw [st,add_mul,← mul_assoc,lp,zero_mul,zero_add,mul_assoc,← mul_assoc (star s),hs,
        one_mul,mul_assoc,h.orth,mul_zero]
  · rw [st,star_mul]
    change (p+s*u*star s)*(p+s*star u*star s) + _ = 1
    rw [eq,add_assoc,← mul_assoc (s*w),← add_mul, mul_assoc s w,← mul_add,h.total,mul_one]
    exact sub_add_cancel _ _

end PureSW
end