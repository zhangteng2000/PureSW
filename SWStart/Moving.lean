import SWStart.Shift

/-! For two complementary isometries with the second a pure shift, move the first coordinate close to the identity. -/
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {u w : H →L[ℂ] H}

theorem iso_norm_apply (hu : star u * u = 1) (x : H) : ‖u x‖ = ‖x‖ := by
  have he : u.adjoint (u x) = x := DFunLike.congr_fun hu x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← ContinuousLinearMap.adjoint_inner_right,he]

def TailVanishes (w : H →L[ℂ] H) : Prop :=
  ∀ x : H, Tendsto (fun n : ℕ => star (w^n) x) atTop (𝓝 0)

theorem iso_zero_limit {s : ℕ → H →L[ℂ] H} (hs : ∀ n, star (s n)*s n = 1)
    {a : ℕ → H} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => s n (a n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,iso_norm_apply (hs _)]
  simpa only [norm_zero] using ha.norm

theorem shift_total (h : SplitPair u w) (ht : TailVanishes w)
    (S T : H →L[ℂ] H) (he : ∀ j : ℕ, S * (w^j*u) = T * (w^j*u)) : S = T := by
  have hz (i : ℕ) : (S-T) * (w^i*u) = 0 := by rw [sub_mul,he,sub_self]
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.ext
  intro x
  have hv := iso_zero_limit (fun n => iso_power h.right n) (ht x)
  have hlim := ((S-T).continuous.tendsto _).comp hv
  rw [map_zero] at hlim
  apply tendsto_nhds_unique (tendsto_const_nhds (x := (S-T) x) (f := atTop (α := ℕ)))
  apply hlim.congr'
  exact Eventually.of_forall fun n => DFunLike.congr_fun (shift_tail h hz n) x

theorem widen_tendsto (h : SplitPair u w) (ht : TailVanishes w) (x : H) :
    Tendsto (fun n : ℕ => widen (w^n) u x) atTop (𝓝 x) := by
  have hv := iso_zero_limit (fun n => iso_power h.right n) (ht x)
  have he (n : ℕ) : star (w^n * u) * (w^n * u) = 1 := by
    rw [star_mul,mul_assoc,← mul_assoc (star (w^n)),iso_power h.right,one_mul,h.left]
  have hl := ((tendsto_const_nhds (x := x)).sub hv).add (iso_zero_limit he (ht x))
  rw [sub_zero,add_zero] at hl
  exact hl

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

theorem shift_orth (h : SplitPair u w) (i j : ℕ) (hij : i ≠ j) :
    star (w^i*u) * (w^j*u) = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (hij rfl).elim
    | succ j => rw [pow_zero,one_mul,pow_succ',← mul_assoc,← mul_assoc,h.orth,zero_mul,zero_mul]
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc,star_mul,mul_assoc,split_rev h,mul_zero]
    | succ j =>
      rw [pow_succ',pow_succ',mul_assoc w,mul_assoc w,star_mul,mul_assoc,
        ← mul_assoc (star w),h.right,one_mul]
      exact ih j (fun he => hij (congrArg Nat.succ he))

theorem shift_frame (h : SplitPair u w) (ht : TailVanishes w)
    (hu : ∀ b ∈ B, Commute u (ρ b)) (hw : ∀ b ∈ B, Commute w (ρ b)) :
    Frame B ρ (fun n => w^n * u) := by
  refine ⟨?_,shift_orth h,shift_total h ht⟩
  intro n
  obtain ⟨v,hv,hc,he⟩ := shift_prefix h (fun t => ∀ b ∈ B, Commute t (ρ b))
    (fun _ _ => Commute.one_left _) hu
    (fun t ht b hb => (hw b hb).mul_left (ht b hb)) (n+1)
  exact ⟨_,v,hv,hc,fun j hj => he j (Nat.lt_succ_of_le hj)⟩

theorem prepend_frame {v : ℕ → H →L[ℂ] H} (hv : Frame B ρ v)
    (h : SplitPair u w) (hu : ∀ b ∈ B, Commute u (ρ b)) (hw : ∀ b ∈ B, Commute w (ρ b)) :
    Frame B ρ (fun j => Nat.casesOn (motive := fun _ => H →L[ℂ] H) j u (fun i => w * v i)) := by
  constructor
  · intro n
    obtain ⟨m,t,hp,hc,he⟩ := hv.complete n
    refine ⟨_,_,split_prepend h hp,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hu
      · simp only [Fin.cons_succ]
        exact fun b hb => (hw b hb).mul_left (hc j b hb)
    · intro j hj
      cases j with
      | zero => exact ⟨0,rfl⟩
      | succ j =>
        obtain ⟨i,hi⟩ := he j (Nat.le_of_succ_le hj)
        exact ⟨i.succ,by rw [Fin.cons_succ,hi]⟩
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j =>
        change star u * (w * v j) = 0
        rw [← mul_assoc,h.orth,zero_mul]
    | succ i =>
      cases j with
      | zero =>
        change star (w*v i) * u = 0
        rw [star_mul,mul_assoc,split_rev h,mul_zero]
      | succ j =>
        change star (w*v i) * (w*v j) = 0
        rw [star_mul,mul_assoc,← mul_assoc (star w),h.right,one_mul]
        exact hv.orth i j (fun he => hij (congrArg Nat.succ he))
  · intro S T hst
    apply split_cancel h (hst 0)
    apply hv.total
    intro i
    rw [mul_assoc,mul_assoc]
    exact hst (i+1)

set_option maxHeartbeats 600000 in
theorem shift_moving (h : SplitPair u w) (ht : TailVanishes w)
    (hu : ∀ b ∈ B, Commute u (ρ b)) (hw : ∀ b ∈ B, Commute w (ρ b)) :
    MovingFrames B ρ := by
  have hv := shift_frame B ρ h ht hu hw
  refine ⟨fun n j => Nat.casesOn (motive := fun _ => H →L[ℂ] H) j (widen (w^n) u) (fun i => w^n*w*(w^i*u)),?_,
    ?_⟩
  swap
  ·
    intro x
    apply (widen_tendsto h ht x).congr'
    exact Eventually.of_forall fun n => rfl
  intro n
  apply prepend_frame B ρ hv (split_widen h (iso_power h.right n))
  · intro b hb
    have hs : Commute (w^n) (ρ b) := (hw b hb).pow_left n
    have ha : Commute (star (w^n)) (ρ b) := by
      have he := congrArg star ((hw _ (star_mem hb)).pow_left n).eq
      rw [star_mul,star_mul,← map_star,star_star] at he
      exact he.symm
    exact ((Commute.one_left _).sub_left (hs.mul_left ha)).add_left
      ((hs.mul_left (hu b hb)).mul_left ha)
  · exact fun b hb => ((hw b hb).pow_left n).mul_left (hw b hb)

theorem split_infinite (h : SplitPair u w) (hu : ∀ a, Commute u (ρ a))
    (hw : ∀ a, Commute w (ρ a)) : InfiniteMultiplicity ρ := by
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    obtain ⟨v,hv,hc,_⟩ := shift_prefix h (fun t => ∀ a, Commute t (ρ a))
      (fun _ => Commute.one_left _) hu (fun _ hc a => (hw a).mul_left (hc a)) n
    exact ⟨v,hv,hc⟩

end PureSW
end