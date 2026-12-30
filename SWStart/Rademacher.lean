import SWStart.NormalDiagonal

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real signs indexed by the entire finite Boolean cube. -/
def rademSign (σ : ι → Bool) (i : ι) : ℝ := if σ i then 1 else -1

omit [Fintype ι] [DecidableEq ι] in
theorem radem_sq_sign (σ : ι → Bool) (i : ι) :
    rademSign σ i * rademSign σ i = 1 := by
  unfold rademSign
  split <;> norm_num

def rademFlip (i : ι) : Equiv.Perm (ι → Bool) :=
  Equiv.piCongrRight (fun k => if k = i then Equiv.swap true false else Equiv.refl Bool)

omit [Fintype ι] in
theorem radem_flip_eq (σ : ι → Bool) (i : ι) :
    rademSign (rademFlip i σ) i = -rademSign σ i := by
  change (if ((if i = i then Equiv.swap true false else Equiv.refl Bool) (σ i)) then
    (1 : ℝ) else -1) = -(if σ i then 1 else -1)
  cases h : σ i <;> simp

omit [Fintype ι] in
theorem radem_flip_ne (σ : ι → Bool) {i j : ι} (h : i ≠ j) :
    rademSign (rademFlip i σ) j = rademSign σ j := by
  change (if ((if j = i then Equiv.swap true false else Equiv.refl Bool) (σ j)) then
    (1 : ℝ) else -1) = (if σ j then 1 else -1)
  simp [h.symm]

theorem radem_cancel (i : ι) (f : (ι → Bool) → ℝ)
    (hf : ∀ σ, f (rademFlip i σ) = -f σ) : ∑ σ, f σ = 0 := by
  have h := Equiv.sum_comp (rademFlip i) f
  simp_rw [hf, Finset.sum_neg_distrib] at h
  linarith

theorem radem_two (i j : ι) :
    (∑ σ : ι → Bool, rademSign σ i * rademSign σ j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  split
  · subst j
    simp [radem_sq_sign]
  · rename_i h
    apply radem_cancel i
    intro σ
    rw [radem_flip_eq, radem_flip_ne σ h, neg_mul]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radem_four_off {i j : ι} (hij : i ≠ j) (k l : ι) :
    (∑ σ : ι → Bool, (rademSign σ i * rademSign σ j) *
      (rademSign σ k * rademSign σ l)) =
      (if i = k then if j = l then (Fintype.card (ι → Bool) : ℝ) else 0 else 0) +
      (if i = l then if j = k then (Fintype.card (ι → Bool) : ℝ) else 0 else 0) := by
  by_cases hk : i = k
  · subst k
    have he (σ : ι → Bool) :
        rademSign σ i * rademSign σ j * (rademSign σ i * rademSign σ l) =
          rademSign σ j * rademSign σ l := by
      rw [mul_mul_mul_comm, radem_sq_sign, one_mul]
    simp only [he, radem_two, if_true, if_neg hij.symm, ite_self, add_zero]
  by_cases hl : i = l
  · subst l
    have he (σ : ι → Bool) :
        rademSign σ i * rademSign σ j * (rademSign σ k * rademSign σ i) =
          rademSign σ j * rademSign σ k := by
      rw [mul_comm (rademSign σ k), mul_mul_mul_comm, radem_sq_sign, one_mul]
    simp only [he, radem_two, if_true, if_neg hk, zero_add]
  rw [if_neg hk, if_neg hl, zero_add]
  apply radem_cancel i
  intro σ
  rw [radem_flip_eq, radem_flip_ne σ hij, radem_flip_ne σ hk,
    radem_flip_ne σ hl, neg_mul, neg_mul]

omit [CompleteSpace H] in
theorem radem_dot_sum_right {J : Type*} [Fintype J] (x : H) (v : J → H) :
    dot x (∑ i, v i) = ∑ i, dot x (v i) := by
  unfold dot
  rw [inner_sum, map_sum]

omit [CompleteSpace H] in
theorem radem_dot_sum_left {J : Type*} [Fintype J] (v : J → H) (x : H) :
    dot (∑ i, v i) x = ∑ i, dot (v i) x := by
  unfold dot
  rw [sum_inner, map_sum]

omit [CompleteSpace H] in
theorem radem_dot_self (x : H) : dot x x = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

omit [CompleteSpace H] in
theorem radem_dot_le (x y : H) : dot x y ≤ (‖x‖^2 + ‖y‖^2) / 2 := by
  unfold dot
  linarith [norm_sub_sq (𝕜 := ℂ) x y, sq_nonneg ‖x-y‖]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace H] in
theorem radem_second (v : ι → H) :
    (∑ σ : ι → Bool, ‖∑ i, rademSign σ i • v i‖^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, ‖v i‖^2 := by
  have he (i : ι) :
      (∑ σ : ι → Bool, ∑ j, (rademSign σ i * rademSign σ j) * dot (v i) (v j)) =
        (Fintype.card (ι → Bool) : ℝ) * ‖v i‖^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, radem_two, ite_mul, zero_mul]
    rw [Fintype.sum_ite_eq, radem_dot_self]
  conv_lhs =>
    enter [2, σ]
    rw [← radem_dot_self, radem_dot_sum_left]
  simp_rw [radem_dot_sum_right, dot_scale, dot_scale', ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [he, Finset.mul_sum]

omit [CompleteSpace H] in
theorem radem_off_diag (v : ι → ι → H) (y : H) {i j : ι} (hij : i ≠ j) :
    (∑ σ : ι → Bool, ∑ k, ∑ l,
        (rademSign σ i * rademSign σ j * (rademSign σ k * rademSign σ l)) *
          dot y (v k l)) =
      (Fintype.card (ι → Bool) : ℝ) * (dot y (v i j) + dot y (v j i)) := by
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, radem_four_off hij, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq, mul_add]

omit [CompleteSpace H] in
theorem radem_diag (v : ι → ι → H) (y : H) (i : ι) :
    (∑ σ : ι → Bool, ∑ k, ∑ l,
        (rademSign σ i * rademSign σ i * (rademSign σ k * rademSign σ l)) *
          dot y (v k l)) =
      (Fintype.card (ι → Bool) : ℝ) * dot y (∑ k, v k k) := by
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  simp_rw [radem_sq_sign, one_mul, ← Finset.sum_mul, radem_two, ite_mul, zero_mul,
    Fintype.sum_ite_eq, radem_dot_sum_right, Finset.mul_sum]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace H] in
theorem radem_matrix_term (v : ι → ι → H) (i j : ι) :
    (∑ σ : ι → Bool, ∑ k, ∑ l,
        (rademSign σ i * rademSign σ j * (rademSign σ k * rademSign σ l)) *
          dot (v i j) (v k l)) ≤
      (Fintype.card (ι → Bool) : ℝ) *
        ((if i = j then dot (v i i) (∑ k, v k k) else 0)
          + (3 * ‖v i j‖^2 + ‖v j i‖^2) / 2) := by
  by_cases hij : i = j
  · subst j
    rw [radem_diag, ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [radem_off_diag v _ hij, ite_eq_right hij, zero_add, radem_dot_self]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [radem_dot_le (v i j) (v j i)]

omit [CompleteSpace H] in
/-- A quadratic sign polynomial with Hilbert space coefficients. -/
theorem radem_matrix (v : ι → ι → H) :
    (∑ σ : ι → Bool, ‖∑ i, ∑ j, (rademSign σ i * rademSign σ j) • v i j‖^2) ≤
      (Fintype.card (ι → Bool) : ℝ) *
        (‖∑ k, v k k‖^2 + 2 * ∑ i, ∑ j, ‖v i j‖^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => radem_matrix_term v i j))
  have hswap : (∑ i, ∑ j, ‖v j i‖^2) = ∑ i, ∑ j, ‖v i j‖^2 := Finset.sum_comm
  conv_rhs at h =>
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_ite_eq,
      ← Finset.sum_div, hswap, ← radem_dot_sum_left, radem_dot_self]
  conv_lhs =>
    enter [2, σ]
    rw [← radem_dot_self]
    simp only [radem_dot_sum_left]
    simp only [radem_dot_sum_right]
    simp only [dot_scale]
    simp only [dot_scale', ← mul_assoc (_ * _) (_ * _) (dot _ _)]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  apply h.trans
  exact le_of_eq (by ring)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rademOp (a : ι → H →L[ℂ] H) (σ : ι → Bool) : H →L[ℂ] H :=
  ∑ i, rademSign σ i • a i

omit [CompleteSpace H] [DecidableEq ι] in
theorem radem_apply (a : ι → H →L[ℂ] H) (σ : ι → Bool) (x : H) :
    rademOp a σ x = ∑ i, rademSign σ i • a i x := by
  simp [rademOp]

omit [CompleteSpace H] in
theorem radem_diff (a b : ι → H →L[ℂ] H) (x : H) :
    (∑ σ : ι → Bool, ‖(rademOp a σ - rademOp b σ) x‖^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, ‖(a i - b i) x‖^2 := by
  simpa only [sub_apply, radem_apply, smul_sub,
    Finset.sum_sub_distrib] using radem_second (fun i => (a i - b i) x)

omit [CompleteSpace H] [DecidableEq ι] in
theorem radem_square (a : ι → H →L[ℂ] H) (σ : ι → Bool) (z : H) :
    (rademOp a σ * rademOp a σ) z =
      ∑ i, ∑ j, (rademSign σ i * rademSign σ j) • (a i (a j z)) := by
  rw [mul_apply_eq_comp, radem_apply, radem_apply]
  have he (t : ℝ) (T : H →L[ℂ] H) (y : H) : T (t • y) = t • T y := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [map_sum, he, Finset.smul_sum, smul_smul]

omit [CompleteSpace H] in
theorem radem_op_matrix (a : ι → H →L[ℂ] H) (z : H) :
    (∑ σ : ι → Bool, ‖(rademOp a σ * rademOp a σ) z‖^2) ≤
      (Fintype.card (ι → Bool) : ℝ) *
        (‖(∑ i, a i * a i) z‖^2 + 2 * ∑ i, ∑ j, ‖a i (a j z)‖^2) := by
  simp_rw [radem_square]
  simpa only [sum_apply, mul_apply_eq_comp]
    using radem_matrix (fun i j => a i (a j z))

omit [DecidableEq ι] in
theorem radem_sa (a : ι → H →L[ℂ] H) (ha : ∀ i, star (a i) = a i)
    (σ : ι → Bool) : star (rademOp a σ) = rademOp a σ := by
  simp [rademOp, star_sum, star_smul, ha]

omit [DecidableEq ι] in
theorem radem_mem {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    (a : ι → H →L[ℂ] H) (ha : ∀ i, a i ∈ R) (σ : ι → Bool) : rademOp a σ ∈ R := by
  exact R.sum_mem (fun i _ => by rw [← Complex.coe_smul]; exact R.smul_mem (ha i) _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem radem_energy (a : ι → H →L[ℂ] H) (ha : ∀ i, star (a i) = a i)
    {C : ℝ} (hc : ‖∑ i, a i * a i‖ ≤ C) (x : H) :
    (∑ i, ‖a i x‖^2) ≤ C * ‖x‖^2 := by
  let D := ∑ i, a i * a i
  have he : (∑ i, ‖a i x‖^2) = dot x (D x) := by
    rw [show D = _ from rfl, sum_apply, radem_dot_sum_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [← radem_dot_self, dot, adj_pair, ha, mul_apply_eq_comp]
    rfl
  rw [he]
  calc
    _ ≤ ‖x‖ * ‖D x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖x‖ * (C * ‖x‖) := by
      gcongr
      exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

/-- The fourth moment of a self-adjoint Rademacher series on a vector.
Only the norm of the sum of squares appears in the bound. -/
theorem radem_fourth (a : ι → H →L[ℂ] H) (ha : ∀ i, star (a i) = a i)
    {C : ℝ} (hc : ‖∑ i, a i * a i‖ ≤ C) (z : H) :
    (∑ σ : ι → Bool, ‖(rademOp a σ * rademOp a σ) z‖^2) ≤
      (Fintype.card (ι → Bool) : ℝ) * (3 * C^2 * ‖z‖^2) := by
  have hC := (norm_nonneg _).trans hc
  have h₁ : ‖(∑ i, a i * a i) z‖^2 ≤ (C * ‖z‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (((∑ i, a i * a i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) 2
  have h₂ : (∑ i, ∑ j, ‖a i (a j z)‖^2) ≤ C * (C * ‖z‖^2) := by
    rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (radem_energy a ha hc z) hC)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => radem_energy a ha hc _
  apply (radem_op_matrix a z).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₁,h₂]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A B C D : H →L[ℂ] H}

/-- The two contractions C = (1+A²)⁻¹ and CA, computed in the given closed algebra. -/
structure RademCut (R : StarSubalgebra ℂ (H →L[ℂ] H)) (A C : H →L[ℂ] H) : Prop where
  mem : A ∈ R
  adj : star A = A
  invmem : C ∈ R
  invbound : ‖C‖ ≤ 1
  bound : ‖C*A‖ ≤ 1
  self : star (C*A) = C*A
  eq : 1-C = C*A*A

theorem radem_cut (hR : IsClosed (R : Set (H →L[ℂ] H))) (ha : A ∈ R)
    (hs : star A = A) : ∃ C, RademCut R A C := by
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := hR
  obtain ⟨c,hc,hn,he⟩ := resolvent_cut (⟨A,ha⟩ : R)
  let T := (c : H →L[ℂ] H)
  have hh : 1-T = T*star A*A := congrArg Subtype.val he
  have hu : ‖T*star A‖ ≤ 1 := hn
  rw [hs] at hh hu
  have hl : T*(1+A*A) = 1 := by
    rw [mul_add,mul_one,← mul_assoc,← hh,add_sub_cancel]
  have hr := congrArg star hl
  rw [star_mul,star_add,star_mul,hs,star_one] at hr
  have ht : star T = T := by
    calc
      _ = (T*(1+A*A))*star T := by rw [hl,one_mul]
      _ = _ := by rw [mul_assoc,hr,mul_one]
  rw [ht] at hr
  refine ⟨T,ha,hs,c.property,hc,hu,?_,hh⟩
  have hcom : Commute A (1+A*A) :=
    (Commute.one_right A).add_right ((Commute.refl A).mul_right (Commute.refl A))
  rw [star_mul,ht,hs]
  calc
    A*T = T*(1+A*A)*(A*T) := by rw [hl,one_mul]
    _ = T*A := by rw [mul_assoc,← mul_assoc (1+A*A),← hcom.eq,mul_assoc A,hr,mul_one]

theorem RademCut.error (h : RademCut R A C) (x : H) :
    ‖(A-C*A) x‖ ≤ ‖(A*A) x‖ := by
  have he : A-C*A = C*A*(A*A) := by
    calc
      _ = (1-C)*A := by rw [sub_mul,one_mul]
      _ = _ := by rw [h.eq,mul_assoc (C*A)]
  rw [he,mul_apply_eq_comp]
  exact ((C*A).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h.bound)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A B C D : H →L[ℂ] H}

theorem RademCut.diff (h : RademCut R A C) (k : RademCut P B D)
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b) (x : H) :
    ‖(C*A-D*B) x‖ ≤ 2 * ‖(A-B) x‖ := by
  have hc : C * D * A = C*A * D := by
    rw [mul_assoc,← (hcomm A h.mem D k.invmem).eq,← mul_assoc]
  have hd : C*A*(D*B)*A = (1-C)*(D*B) := by
    rw [mul_assoc (C*A),← (hcomm A h.mem (D*B) (P.mul_mem k.invmem k.mem)).eq,
      ← mul_assoc (C*A),← h.eq]
  have he : C*A-D*B = (C*D - C*A*(D*B)) * (A-B) := by
    rw [sub_mul,mul_sub,mul_sub,hc,hd,mul_assoc (C*A) (D*B),← k.eq,
      mul_assoc C D B,sub_mul,one_mul,mul_sub,mul_one]
    abel
  have hn : ‖C*D - C*A*(D*B)‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    have h₁ : ‖C*D‖ ≤ 1 := (norm_mul_le _ _).trans
      (mul_le_one₀ h.invbound (norm_nonneg _) k.invbound)
    have h₂ : ‖C*A*(D*B)‖ ≤ 1 := (norm_mul_le _ _).trans
      (mul_le_one₀ h.bound (norm_nonneg _) k.bound)
    linarith
  rw [he,mul_apply_eq_comp]
  exact ((C*D - C*A*(D*B)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem radem_truncate (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hP : IsClosed (P : Set (H →L[ℂ] H)))
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b)
    (ha : A ∈ R) (hsa : star A = A) (hb : B ∈ P) (hsb : star B = B) :
    ∃ U ∈ R, ∃ V ∈ P, star U = U ∧ star V = V ∧ ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧
      (∀ x, ‖(U-V) x‖ ≤ 2 * ‖(A-B) x‖) ∧
      (∀ z, ‖(A-U) z‖ ≤ ‖(A*A) z‖) ∧ (∀ z, ‖(B-V) z‖ ≤ ‖(B*B) z‖) := by
  obtain ⟨C,h⟩ := radem_cut hR ha hsa
  obtain ⟨D,k⟩ := radem_cut hP hb hsb
  exact ⟨C*A,R.mul_mem h.invmem ha,D*B,P.mul_mem k.invmem hb,
    h.self,k.self,h.bound,k.bound,h.diff k hcomm,h.error,k.error⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform control on the self-adjoint unit balls of two algebras. -/
def RademControl (R P : StarSubalgebra ℂ (H →L[ℂ] H)) (x z : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ U ∈ R, ∀ V ∈ P,
    star U = U → star V = V → ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
      ‖(U-V) x‖ < δ → ‖(U-V) z‖ < ε

theorem radem_four_terms {t M u v w s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ t*u + t*v + t + M*w) :
    s^2 ≤ 4 * t^2 * (u^2 + v^2 + 1) + 4 * M^2 * w^2 := by
  have h₁ := pow_le_pow_left₀ hs h 2
  nlinarith only [h₁,sq_nonneg (t*u - t*v),sq_nonneg (t - M*w),
    sq_nonneg (t*u + t*v - (t + M*w))]

theorem radem_scale_op (t : ℝ) (ht : 0 < t) (A : H →L[ℂ] H) (z : H) :
    ‖(((t : ℂ) • A)*((t : ℂ) • A)) z‖ = t^2 * ‖(A*A) z‖ := by
  rw [smul_mul_assoc,mul_smul_comm,smul_apply,smul_apply,norm_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,sq,mul_assoc]

theorem radem_scale_diff (t : ℝ) (ht : 0 < t) (A B : H →L[ℂ] H) (z : H) :
    ‖(((t : ℂ) • A)-((t : ℂ) • B)) z‖ = t * ‖(A-B) z‖ := by
  rw [← smul_sub,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem radem_tri (A B U V : H →L[ℂ] H) (z : H) :
    ‖(A-B) z‖ ≤ ‖(A-U) z‖ + ‖(B-V) z‖ + ‖(U-V) z‖ := by
  have he : A-B = (A-U)-(B-V)+(U-V) := by abel
  rw [he,add_apply,sub_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

theorem RademControl.affine (hc : RademControl R P x z)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U ∈ R, ∀ V ∈ P, star U = U → star V = V →
      ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → ‖(U-V) z‖ ≤ η + M * ‖(U-V) x‖ := by
  obtain ⟨δ,hd,hh⟩ := hc η hη
  have hm : 0 ≤ 2 * ‖z‖ / δ := by positivity
  refine ⟨_,hm,?_⟩
  intro U hu V hv su sv bu bv
  by_cases h : ‖(U-V) x‖ < δ
  · exact (hh U hu V hv su sv bu bv h).le.trans
      (le_add_of_nonneg_right (mul_nonneg hm (norm_nonneg _)))
  have hn : ‖U-V‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  calc
    _ ≤ 2 * ‖z‖ := ((U-V).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    _ = (2 * ‖z‖ / δ) * δ := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (le_of_not_gt h) hm).trans
      (le_add_of_nonneg_left hη.le)

/-- A scalar estimate uniform in the two operators. The coefficient of the
fourth-moment contribution can be chosen arbitrarily small. -/
theorem RademControl.pointwise (hc : RademControl R P x z)
    (hR : IsClosed (R : Set (H →L[ℂ] H))) (hP : IsClosed (P : Set (H →L[ℂ] H)))
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b)
    {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ A ∈ R, ∀ B ∈ P, star A = A → star B = B →
      ‖(A-B) z‖^2 ≤ 4 * t^2 * (‖(A*A) z‖^2 + ‖(B*B) z‖^2 + 1) +
        K * ‖(A-B) x‖^2 := by
  obtain ⟨M,hM,hh⟩ := hc.affine (sq_pos_of_pos ht)
  refine ⟨4 * (2*M)^2 + 1,by positivity,?_⟩
  intro A ha B hb sa sb
  have hs {S : H →L[ℂ] H} (h : star S = S) :
      star ((t:ℂ) • S) = (t:ℂ) • S := by simp [star_smul,h]
  obtain ⟨U,hu,V,hv,su,sv,bu,bv,hx,hA,hB⟩ :=
    radem_truncate hR hP hcomm (R.smul_mem ha (t:ℂ)) (hs sa)
      (P.smul_mem hb (t:ℂ)) (hs sb)
  specialize hx x
  specialize hA z
  specialize hB z
  rw [radem_scale_diff t ht] at hx
  rw [radem_scale_op t ht] at hA hB
  have htri := (radem_tri ((t:ℂ) • A) ((t:ℂ) • B) U V z).trans
    (add_le_add (add_le_add hA hB) (hh U hu V hv su sv bu bv))
  rw [radem_scale_diff t ht] at htri
  have hbnd : ‖(A-B) z‖ ≤ t * ‖(A*A) z‖ + t * ‖(B*B) z‖ + t +
      2*M * ‖(A-B) x‖ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [htri, mul_le_mul_of_nonneg_left hx hM]
  apply (radem_four_terms (norm_nonneg _) hbnd).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

/-- The normalized fourth moment is bounded by C. We avoid dividing by the
size of the cube so this form is also convenient for subsequent sums. -/
def RademMoment (a : ι → H →L[ℂ] H) (z : H) (C : ℝ) : Prop :=
  (∑ σ : ι → Bool, ‖(rademOp a σ * rademOp a σ) z‖^2) ≤
    (Fintype.card (ι → Bool) : ℝ) * C

theorem radem_moment (a : ι → H →L[ℂ] H) (ha : ∀ i, star (a i) = a i)
    {C : ℝ} (hc : ‖∑ i, a i * a i‖ ≤ C) (z : H) : RademMoment a z (3*C^2*‖z‖^2) :=
  radem_fourth a ha hc z

theorem radem_sum_bound {t K C : ℝ} (a b : ι → H →L[ℂ] H)
    (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ P)
    (sa : ∀ i, star (a i) = a i) (sb : ∀ i, star (b i) = b i)
    (ma : RademMoment a z C) (mb : RademMoment b z C)
    (hp : ∀ A ∈ R, ∀ B ∈ P, star A = A → star B = B →
      ‖(A-B) z‖^2 ≤ 4 * t^2 * (‖(A*A) z‖^2 + ‖(B*B) z‖^2 + 1) +
        K * ‖(A-B) x‖^2) :
    (∑ i, ‖(a i-b i) z‖^2) ≤ 4*t^2*(C+C+1) + K*(∑ i, ‖(a i-b i) x‖^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun σ _ => hp _ (radem_mem a ha σ) _ (radem_mem b hb σ)
      (radem_sa a sa σ) (radem_sa b sb σ))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, radem_diff,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hcard : 0 < (Fintype.card (ι → Bool) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hcard
  apply h.trans
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add ma mb)
    (show 0 ≤ 4 * t^2 by positivity)
  linarith only [h₁]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

/-- Uniform transfer for all finite families with a common fourth-moment bound. -/
theorem RademControl.columns_of_moment (hc : RademControl R P x z)
    (hR : IsClosed (R : Set (H →L[ℂ] H))) (hP : IsClosed (P : Set (H →L[ℂ] H)))
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b)
    {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type*) [Fintype J] [DecidableEq J]
      (a b : J → H →L[ℂ] H), (∀ i, a i ∈ R) → (∀ i, b i ∈ P) →
      (∀ i, star (a i) = a i) → (∀ i, star (b i) = b i) →
      RademMoment a z C → RademMoment b z C →
      (∑ i, ‖(a i-b i) x‖^2) ≤ δ → (∑ i, ‖(a i-b i) z‖^2) < ε := by
  let t := Real.sqrt (ε / (16 * (C+C+1)))
  have ht : 0 < t := by unfold t; positivity
  have he : 4*t^2*(C+C+1) = ε/4 := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    have hn : 0 < C+C+1 := by positivity
    field_simp
    <;> ring
  obtain ⟨K,hK,h⟩ := hc.pointwise hR hP hcomm ht
  refine ⟨ε/(2*K),by positivity,?_⟩
  intro J _ _ a b ha hb sa sb ma mb hx
  have hδ : K * (∑ i, ‖(a i-b i) x‖^2) ≤ ε/2 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  exact (radem_sum_bound a b ha hb sa sb ma mb h).trans_lt (by linarith only [he,hδ,hε])

/-- Uniform transfer under a common norm bound on the two sums of squares. -/
theorem RademControl.columns (hc : RademControl R P x z)
    (hR : IsClosed (R : Set (H →L[ℂ] H))) (hP : IsClosed (P : Set (H →L[ℂ] H)))
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type*) [Fintype J] [DecidableEq J]
      (a b : J → H →L[ℂ] H), (∀ i, a i ∈ R) → (∀ i, b i ∈ P) →
      (∀ i, star (a i) = a i) → (∀ i, star (b i) = b i) →
      ‖∑ i, a i * a i‖ ≤ C → ‖∑ i, b i * b i‖ ≤ C →
      (∑ i, ‖(a i-b i) x‖^2) ≤ δ → (∑ i, ‖(a i-b i) z‖^2) < ε := by
  obtain ⟨δ,hδ,h⟩ := hc.columns_of_moment hR hP hcomm
    (show 0 ≤ 3*C^2*‖z‖^2 by positivity) hε
  refine ⟨δ,hδ,?_⟩
  intro J _ _ a b ha hb sa sb ca cb
  exact h J a b ha hb sa sb (radem_moment a sa ca _) (radem_moment b sb cb _)

end PureSW
end
