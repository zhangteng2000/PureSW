import SWStart.WeakColumns
import SWStart.ModConj

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

structure RadBound (R : StarSubalgebra ℂ (H →L[ℂ] H)) (A C : H →L[ℂ] H) : Prop where
  mem : A ∈ R
  invmem : C ∈ R
  invbound : ‖C‖ ≤ 1
  bound : ‖C*A‖ ≤ 1
  self : star C = C
  eq : 1-C = C*A*star A

theorem radBound_exists (hR : IsClosed (R : Set (H →L[ℂ] H))) (ha : A ∈ R) :
    ∃ C, RadBound R A C := by
  let _ : IsClosed (R : Set (H →L[ℂ] H)) := hR
  obtain ⟨c,hc,hn,he⟩ := resolvent_cut (⟨star A,star_mem ha⟩ : R)
  let T := (c : H →L[ℂ] H)
  have hh : 1-T = T*star (star A)*star A := congrArg Subtype.val he
  have hu : ‖T*star (star A)‖ ≤ 1 := hn
  rw [star_star] at hh hu
  have hl : T*(1+A*star A) = 1 := by
    rw [mul_add,mul_one,← mul_assoc,← hh,add_sub_cancel]
  have hr := congrArg star hl
  rw [star_mul,star_add,star_mul,star_star,star_one] at hr
  have ht : star T = T := by
    calc
      _ = (T*(1+A*star A))*star T := by rw [hl,one_mul]
      _ = _ := by rw [mul_assoc,hr,mul_one]
  exact ⟨T,ha,c.property,hc,hu,ht,hh⟩

theorem RadBound.error (h : RadBound R A C) (x : H) :
    ‖(A-C*A) x‖ ≤ ‖(star A*A) x‖ := by
  have he : A-C*A = C*A*(star A*A) := by
    calc
      _ = (1-C)*A := by rw [sub_mul,one_mul]
      _ = _ := by rw [h.eq,mul_assoc (C*A)]
  rw [he,mul_apply_eq_comp]
  exact ((C*A).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h.bound)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {P : StarSubalgebra ℂ (H →L[ℂ] H)} {B : H →L[ℂ] H}

theorem RadBound.left_inv (h : RadBound R A C) : C*(1 + A*star A) = 1 := by
  rw [mul_add,mul_one,← mul_assoc,← h.eq,add_sub_cancel]

theorem RadBound.right_inv (h : RadBound R A C) : (1 + A*star A)*C = 1 := by
  have hh := congrArg star h.left_inv
  rwa [star_mul,h.self,star_add,star_mul,star_star,star_one] at hh

theorem RadBound.mirror (h : RadBound R A C)
    (k : RadBound P (j.mirror (star A)) D) :
    j.mirror (star (C*A)) = D * j.mirror (star A) := by
  have hone : j.mirror 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    rw [j.apply,one_apply_eq_self,j.invol,one_apply_eq_self]
  have hi := congrArg j.mirror h.right_inv
  rw [j.mul,j.mirror_add,hone,j.mul] at hi
  rw [star_mul,h.self,j.mul]
  let B := j.mirror (star A)
  have hb : star B = j.mirror A := by unfold B; rw [j.star_mirror,star_star]
  have he : (1+B*star B)*B = B*(1+j.mirror A * B) := by
    rw [add_mul,one_mul,hb,mul_add,mul_one,mul_assoc]
  change B * j.mirror C = D*B
  calc
    _ = (D*(1+B*star B)) * (B*j.mirror C) := by rw [k.left_inv,one_mul]
    _ = _ := by
      rw [mul_assoc D,← mul_assoc (1+B*star B),he,mul_assoc B,hi,mul_one]

theorem RadBound.identity (h : RadBound R A C) (k : RadBound P B D)
    (hc : ∀ a ∈ R, ∀ b ∈ P, Commute a b) (r : ℝ) :
    C*A - r • (D*B) =
      C*D*(A-r • B) + C*A*(D*B)*(star B-r • star A) := by
  have h₁ : C * D * A = C*A * D := by
    rw [mul_assoc,← (hc A h.mem D k.invmem).eq,← mul_assoc]
  have h₂ : C*A*(D*B)*star A = (1-C)*(D*B) := by
    have hs : star A ∈ R := star_mem h.mem
    rw [mul_assoc (C*A),← (hc _ hs _ (P.mul_mem k.invmem k.mem)).eq,
      ← mul_assoc (C*A),← h.eq]
  rw [mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,h₁,h₂,
    mul_assoc (C*A) (D*B),← k.eq,mul_assoc C D B,sub_mul,one_mul,mul_sub,mul_one,
    smul_sub]
  abel
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {P : StarSubalgebra ℂ (H →L[ℂ] H)} {B : H →L[ℂ] H}

theorem RadBound.diff (h : RadBound R A C) (k : RadBound P B D)
    (hc : ∀ a ∈ R, ∀ b ∈ P, Commute a b) (r : ℝ) (x : H) :
    ‖(C*A-r • (D*B)) x‖ ≤ ‖(A-r • B) x‖ + ‖(star B-r • star A) x‖ := by
  have h₁ : ‖C*D‖ ≤ 1 := (norm_mul_le _ _).trans
    (mul_le_one₀ h.invbound (norm_nonneg _) k.invbound)
  have h₂ : ‖C*A*(D*B)‖ ≤ 1 := (norm_mul_le _ _).trans
    (mul_le_one₀ h.bound (norm_nonneg _) k.bound)
  rw [h.identity k hc r,add_apply,mul_apply_eq_comp,mul_apply_eq_comp (C*A*(D*B))]
  apply (norm_add_le _ _).trans
  exact add_le_add (((C*D).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁))
    (((C*A*(D*B)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h₂))

def radFreq (j : ModConj H) (r : ℝ) (x : H) (A : H →L[ℂ] H) : H :=
  A x - r • j.J (star A x)

theorem radFreq_eq (hj : j.J x = x) (r : ℝ) (A : H →L[ℂ] H) :
    radFreq j r x A = (A-r • j.mirror (star A)) x := by
  rw [radFreq,sub_apply,smul_apply,j.apply,hj]

theorem radFreq_adj (hj : j.J x = x) (r : ℝ) (A : H →L[ℂ] H) :
    ‖(star (j.mirror (star A)) - r • star A) x‖ = ‖radFreq j r x A‖ := by
  rw [← j.norm (radFreq j r x A),radFreq,map_sub,map_smul,j.invol,
    j.star_mirror,star_star,sub_apply,smul_apply,j.apply,hj]

theorem radFreq_bound (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (r : ℝ) (ha : A ∈ R) :
    ∃ U ∈ R, ‖U‖ ≤ 1 ∧ ‖radFreq j r x U‖ ≤ 2*‖radFreq j r x A‖ ∧
      ‖(A-U) x‖ ≤ ‖(star A*A) x‖ := by
  obtain ⟨C,h⟩ := radBound_exists hR ha
  obtain ⟨D,k⟩ := radBound_exists (Set.isClosed_centralizer _) (hm (star A) (star_mem ha))
  refine ⟨C*A,R.mul_mem h.invmem ha,h.bound,?_,h.error x⟩
  have he := h.diff k (fun a ha b hb => (commutant_iff.mp hb a ha).symm) r x
  rw [radFreq_adj hj,← radFreq_eq hj,← two_mul] at he
  rw [radFreq_eq hj r (C*A),h.mirror k]
  exact he
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

theorem radFreq_star (a : ι → H →L[ℂ] H) (σ : ι → Bool) :
    star (rademOp a σ) = rademOp (star a) σ := by
  simp only [rademOp,star_sum,star_smul,star_trivial,Pi.star_apply]

theorem radFreq_mass (a : ι → H →L[ℂ] H) (x : H) :
    (∑ σ : ι → Bool, ‖rademOp a σ x‖^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, ‖a i x‖^2 := by
  simp_rw [radem_apply]
  exact radem_second _

theorem radFreq_sum (a : ι → H →L[ℂ] H) (j : ModConj H) (r : ℝ) (x : H) :
    (∑ σ : ι → Bool, ‖radFreq j r x (rademOp a σ)‖^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, ‖radFreq j r x (a i)‖^2 := by
  have h (σ : ι → Bool) :
      radFreq j r x (rademOp a σ) = ∑ i, rademSign σ i • radFreq j r x (a i) := by
    simp only [radFreq,radFreq_star,radem_apply,Pi.star_apply,map_sum,map_smul,
      Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simp_rw [h]
  exact radem_second _

theorem radFreq_square (a : ι → H →L[ℂ] H) (σ : ι → Bool) (x : H) :
    (star (rademOp a σ) * rademOp a σ) x =
      ∑ i, ∑ k, (rademSign σ i * rademSign σ k) • (star (a i) (a k x)) := by
  rw [radFreq_star,mul_apply_eq_comp,radem_apply,radem_apply]
  have he (t : ℝ) (T : H →L[ℂ] H) (y : H) : T (t • y) = t • T y := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [Pi.star_apply,map_sum,he,Finset.smul_sum,smul_smul]

theorem radFreq_energy (a : ι → H →L[ℂ] H)
    {L : ℝ} (hc : ‖∑ i, star (a i)*a i‖ ≤ L) (x : H) :
    (∑ i, ‖a i x‖^2) ≤ L*‖x‖^2 := by
  let D := ∑ i, star (a i)*a i
  have he : (∑ i, ‖a i x‖^2) = dot x (D x) := by
    rw [show D = _ from rfl,sum_apply,radem_dot_sum_right]
    exact Finset.sum_congr rfl (fun i _ => by rw [← radem_dot_self,dot,adj_pair,mul_apply_eq_comp]; rfl)
  rw [he]
  calc
    _ ≤ ‖x‖ * ‖D x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖x‖ * (L * ‖x‖) := by
      gcongr
      exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

theorem radFreq_fourth (a : ι → H →L[ℂ] H) {L : ℝ}
    (hc : ‖∑ i, star (a i)*a i‖ ≤ L) (hr : ‖∑ i, a i*star (a i)‖ ≤ L)
    (hx : ‖x‖ = 1) :
    (∑ σ : ι → Bool, ‖(star (rademOp a σ)*rademOp a σ) x‖^2) ≤
      (Fintype.card (ι → Bool) : ℝ) * (3*L^2) := by
  have hL := (norm_nonneg _).trans hc
  have h₁ : ‖(∑ i, star (a i)*a i) x‖^2 ≤ L^2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (((∑ i, star (a i)*a i).le_opNorm _).trans (by rw [hx,mul_one]; exact hc)) 2
  have hr' : ‖∑ i, star (star (a i))*star (a i)‖ ≤ L := by simpa only [star_star]
  have h₂ : (∑ i, ∑ k, ‖star (a i) (a k x)‖^2) ≤ L * (L * ‖x‖^2) := by
    rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (radFreq_energy a hc x) hL)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => radFreq_energy (fun i => star (a i)) hr' _
  rw [hx] at h₂
  simp_rw [radFreq_square]
  apply (radem_matrix (fun i k => star (a i) (a k x))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [sum_apply,mul_apply_eq_comp] at h₁
  linarith only [h₁,h₂]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

theorem radFreq_scale (j : ModConj H) (x : H) (r t : ℝ) (A : H →L[ℂ] H) :
    radFreq j r x (t • A) = t • radFreq j r x A := by
  simp only [radFreq,smul_apply,star_smul,star_trivial,map_smul,smul_sub]
  rw [smul_comm r t]

theorem radFreq_rescale (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (r : ℝ) (ha : A ∈ R) {t : ℝ} (ht : 0 < t) :
    ∃ U ∈ R, ‖U‖ ≤ 1 ∧ ‖radFreq j r x U‖ ≤ 2*t*‖radFreq j r x A‖ ∧
      t^2*‖A x‖^2 ≤ 2*(‖U x‖^2+t^4*‖(star A*A) x‖^2) := by
  have htA : t • A ∈ R := by rw [← Complex.coe_smul]; exact R.smul_mem ha _
  obtain ⟨U,hU,hb,he,hd⟩ := radFreq_bound hR hm hj r htA
  rw [radFreq_scale,norm_smul,Real.norm_of_nonneg ht.le,← mul_assoc] at he
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,smul_apply,
    norm_smul,Real.norm_of_nonneg (by positivity)] at hd
  refine ⟨U,hU,hb,he,?_⟩
  have hp := radTwo (U x) ((t • A-U) x)
  rw [sub_apply,add_sub_cancel,smul_apply,norm_smul,Real.norm_of_nonneg ht.le,mul_pow] at hp
  rw [sub_apply,smul_apply] at hd
  linarith only [hp,pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem radFreq_point (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (hx : ‖x‖ = 1) (r : ℝ) (ha : A ∈ R)
    {t ε m : ℝ} (ht : 0 < t) (hε : 0 < ε) (hM : 0 < m)
    (hn : ¬ ∃ U ∈ R, ‖U‖ ≤ 1 ∧ m ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε) :
    ε^2*t^2*‖A x‖^2 ≤
      2*ε^2*m + 8*t^2*‖radFreq j r x A‖^2 + 2*ε^2*t^4*‖(star A*A) x‖^2 := by
  obtain ⟨U,hU,hb,he,hd⟩ := radFreq_rescale hR hm hj r ha ht
  have hp : ε^2*‖U x‖^2 ≤ ε^2*m + ‖radFreq j r x U‖^2 := by
    rcases le_total (‖U x‖^2) m with hu | hu
    · exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have h : ε ≤ ‖radFreq j r x U‖ := le_of_not_gt (fun h => hn ⟨U,hU,hb,hu,h⟩)
      have h₁ : ‖U x‖ ≤ 1 := (U.le_opNorm _).trans (by rw [hx,mul_one];exact hb)
      have h₂ : ‖U x‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      exact (mul_le_of_le_one_right (sq_nonneg _) h₂).trans
        ((pow_le_pow_left₀ hε.le h 2).trans (le_add_of_nonneg_left (by positivity)))
  linarith only [hp,pow_le_pow_left₀ (norm_nonneg _) he 2,mul_le_mul_of_nonneg_left hd (sq_nonneg ε)]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

theorem radFreq_average (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (hx : ‖x‖ = 1) (r : ℝ)
    {a : ι → H →L[ℂ] H} (ha : ∀ i, a i ∈ R)
    {t ε m L : ℝ} (ht : 0 < t) (hε : 0 < ε) (hM : 0 < m)
    (hc : ‖∑ i, star (a i)*a i‖ ≤ L) (hr : ‖∑ i, a i*star (a i)‖ ≤ L)
    (hn : ¬ ∃ U ∈ R, ‖U‖ ≤ 1 ∧ m ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε) :
    ε^2*t^2*(∑ i, ‖a i x‖^2) ≤
      2*ε^2*m + 8*t^2*(∑ i, ‖radFreq j r x (a i)‖^2) + 6*ε^2*t^4*L^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    radFreq_point hR hm hj hx r (radem_mem a ha σ) ht hε hM hn)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,radFreq_mass,radFreq_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have h₄ := mul_le_mul_of_nonneg_left (radFreq_fourth a hc hr hx)
    (show 0 ≤ 2*ε^2*t^4 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (ι → Bool) : ℝ) by positivity)
  linarith only [h,h₄]

theorem radFreq_numbers {c t ε L : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hε : 0 < ε) (hL : t^2*(L^2+1) ≤ c/24) :
    2*ε^2*(c*t^2/8) + 8*t^2*(c*ε^2/32) + 6*ε^2*t^4*L^2 < ε^2*t^2*c := by
  linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ ε^2*t^2 by positivity),
    show 0 < ε^2*t^4 by positivity,show 0 < ε^2*t^2*c by positivity]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

universe uJ

/-- A uniformly bounded row and column of approximate frequency vectors gives
one contraction of the same approximate frequency with a positive mass bound.
The constants do not depend on the frequency multiplier. -/
theorem radFreq_recover (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (hx : ‖x‖ = 1) {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, 0 < ε → ∀ (I : Type uJ) [Fintype I]
      (a : I → H →L[ℂ] H), (∀ i, a i ∈ R) →
      ‖∑ i, star (a i)*a i‖ ≤ L → ‖∑ i, a i*star (a i)‖ ≤ L →
      c ≤ (∑ i, ‖a i x‖^2) →
      ∀ r : ℝ, (∑ i, ‖radFreq j r x (a i)‖^2) ≤ c*ε^2/32 →
      ∃ U ∈ R, ‖U‖ ≤ 1 ∧ m ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  classical
  let t := Real.sqrt ((c/24)/(L^2+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2*(L^2+1) ≤ c/24 := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨c*t^2/8,by positivity,?_⟩
  intro ε hε I _ a ha hcol hrow hmass r he
  by_contra hn
  have h := radFreq_average hR hm hj hx r ha ht hε (show 0 < c*t^2/8 by positivity)
    hcol hrow hn
  apply (radFreq_numbers hc ht hε ht').not_ge
  apply le_trans (mul_le_mul_of_nonneg_left hmass (by positivity)) (h.trans _)
  gcongr
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

omit [DecidableEq ι]

def radMirror (j : ModConj H) (a : ι → H →L[ℂ] H) (i : ι) := j.mirror (star (a i))

omit [Fintype ι] in
theorem radMirror_star (j : ModConj H) (a : ι → H →L[ℂ] H) :
    radMirror j (star a) = star (radMirror j a) := by
  funext i
  simp only [radMirror,Pi.star_apply,j.star_mirror]

theorem radWeight_mirror (j : ModConj H) (a : ι → H →L[ℂ] H) :
    radWeight (radMirror j a) = j.mirror (radWeight a) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [radWeight,radMirror,j.star_mirror,star_star,j.apply,add_apply,
    sum_apply,mul_apply_eq_comp,map_add,map_sum,j.invol]
  rw [add_comm]

theorem radFreq_distance (hj : j.J x = x) (r : ℝ) (a : ι → H →L[ℂ] H) :
    radDist a ((r:ℂ) • radMirror j a) x = ∑ i, ‖radFreq j r x (a i)‖^2 := by
  simp only [radDist,Pi.smul_apply,radMirror,Complex.coe_smul,radFreq_eq hj]

omit [Fintype ι] in
theorem radFreq_swap (j : ModConj H) (x : H) {r : ℝ} (hr : 0 < r) (A : H →L[ℂ] H) :
    r • radFreq j r⁻¹ x (star A) = -(j.J (radFreq j r x A)) := by
  simp only [radFreq,star_star,smul_sub,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,
    map_sub,map_smul,j.invol]
  abel

theorem radFreq_swap_sum (j : ModConj H) (x : H) {r : ℝ} (hr : 0 < r)
    (a : ι → H →L[ℂ] H) :
    r^2 * (∑ i, ‖radFreq j r⁻¹ x (star a i)‖^2) = ∑ i, ‖radFreq j r x (a i)‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,← mul_pow]
  have he := congrArg norm (radFreq_swap j x hr (a i))
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_neg,j.norm] at he
  rw [he]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {p : H →L[ℂ] H} {a : ι → H →L[ℂ] H} {t : ℝ}

omit [DecidableEq ι]

theorem radFreq_cut_side (hm : ∀ b ∈ R, j.mirror b ∈ commutantAlgebra R)
    (hj : j.J x = x) (ha : ∀ i, a i ∈ R)
    (hp : RadSlice (radWeight a) t p) (hpr : p ∈ R) (r : ℝ) :
    radDist a (radCompress a p) x ≤
      4*(∑ i, ‖radFreq j r x (a i)‖^2) +
      (4*r^2+2)*(‖p x‖ * ‖radWeight a x‖) := by
  have hb (i : ι) : radMirror j a i ∈ commutantAlgebra R := hm _ (star_mem (ha i))
  have h₁ : Commute p (radWeight (radMirror j a)) :=
    (commutant_iff.mp (radWeight_mem hb) _ hpr).symm
  have h := radCompress_scaled hp h₁
    (fun i => (commutant_iff.mp (hb i) _ hpr).symm) x (r:ℂ)
  rw [radFreq_distance hj,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    radWeight_mirror,j.apply,hj,j.norm] at h
  linarith only [h]

theorem radFreq_cut (hm : ∀ b ∈ R, j.mirror b ∈ commutantAlgebra R)
    (hj : j.J x = x) (ha : ∀ i, a i ∈ R)
    (hp : RadSlice (radWeight a) t p) (hpr : p ∈ R) (hr : 0 < r) :
    radDist a (radCompress a p) x + r^2*radDist (star a) (star (radCompress a p)) x ≤
      8*(∑ i, ‖radFreq j r x (a i)‖^2) +
      (6*r^2+6)*(‖p x‖ * ‖radWeight a x‖) := by
  have h₁ := radFreq_cut_side hm hj ha hp hpr r
  have hs (i : ι) : star a i ∈ R := star_mem (ha i)
  have hp' : RadSlice (radWeight (star a)) t p := by rwa [radWeight_adj]
  have h₂ := mul_le_mul_of_nonneg_left (radFreq_cut_side hm hj hs hp' hpr r⁻¹) (sq_nonneg r)
  rw [radWeight_adj,mul_add,mul_left_comm (r^2 : ℝ) 4,
    radFreq_swap_sum j x hr] at h₂
  have he : r^2 * (4*r⁻¹^2+2) = 4+2*r^2 := by field_simp <;> ring
  rw [← mul_assoc (r^2) (4*r⁻¹^2+2),he] at h₂
  rw [radCompress_star a hp.self]
  linarith only [h₁,h₂]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

omit [DecidableEq ι]

theorem radFreq_compare (j : ModConj H) (r : ℝ) (x : H) (a b : ι → H →L[ℂ] H) :
    (∑ i, ‖radFreq j r x (b i)‖^2) ≤ 2*(∑ i, ‖radFreq j r x (a i)‖^2)
      + 4*(radDist a b x + r^2*radDist (star a) (star b) x) := by
  simp only [radDist,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h₁ :
      radFreq j r x (b i) = radFreq j r x (a i) +
        (-(a i-b i) x + r • j.J ((star (a i)-star (b i)) x)) := by
    simp only [radFreq,sub_apply,map_sub,smul_sub]
    abel
  have h₂ := radTwo (-(a i-b i) x) (r • j.J ((star (a i)-star (b i)) x))
  rw [norm_neg,norm_smul,Real.norm_eq_abs,j.norm,mul_pow,sq_abs] at h₂
  rw [h₁,Pi.star_apply,Pi.star_apply]
  exact (radTwo _ _).trans (by linarith only [h₂])

theorem radMass_compare (a b : ι → H →L[ℂ] H) (x : H) :
    (∑ i, ‖a i x‖^2) ≤ 2*((∑ i, ‖b i x‖^2)+radDist a b x) := by
  rw [radDist,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := radTwo (b i x) ((a i-b i) x)
  rw [sub_apply,add_sub_cancel] at h
  rw [sub_apply]
  exact h
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {α K : Type*} [Fintype K] {u : K → α} {w : K → ℝ}
  {a b : α → ι → H →L[ℂ] H} {R : StarSubalgebra ℂ (H →L[ℂ] H)}
omit [DecidableEq ι]

theorem radMass_mix (a : α → ι → H →L[ℂ] H) (u : K → α)
    (hw : ∀ k, 0 ≤ w k) (x : H) :
    (∑ i, ‖radMix a u w i x‖^2) = ∑ k, w k * (∑ i, ‖a (u k) i x‖^2) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [radMix,smul_apply,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw k)]

theorem radFreq_mix (j : ModConj H) (r : ℝ) (a : α → ι → H →L[ℂ] H)
    (u : K → α) (hw : ∀ k, 0 ≤ w k) (x : H) :
    (∑ i, ‖radFreq j r x (radMix a u w i)‖^2) =
      ∑ k, w k * (∑ i, ‖radFreq j r x (a (u k) i)‖^2) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [radMix,Complex.coe_smul,radFreq_scale,norm_smul,mul_pow,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw k)]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {α : Type*} {l : Filter α} [l.NeBot] {a : α → ι → H →L[ℂ] H}
  {Y : H →L[ℂ] H} {δ c : ℝ}

omit [DecidableEq ι] in
theorem radFreq_weak_mix
    (ha : ∀ y v, Tendsto (fun i => ⟪v,radWeight (a i) y⟫_ℂ) l (𝓝 ⟪v,Y y⟫_ℂ))
    (hm : ∀ᶠ i in l, c ≤ (∑ k, ‖a i k x‖^2) ∧ (∑ k, ‖radFreq j r x (a i k)‖^2) ≤ δ)
    (F : Finset H) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : Fintype K) (u : K → α) (w : K → ℝ),
      c ≤ (∑ k, ‖radMix a u w k x‖^2) ∧
      (∑ k, ‖radFreq j r x (radMix a u w k)‖^2) ≤ δ ∧
      ∀ y ∈ F, ‖radWeight (radMix a u w) y - Y y‖ ≤ δ := by
  classical
  let s := {i | c ≤ (∑ k, ‖a i k x‖^2) ∧ (∑ k, ‖radFreq j r x (a i k)‖^2) ≤ δ}
  obtain ⟨i₀,h₀⟩ := hm.exists
  let g : α → α := fun i => if i ∈ s then i else i₀
  have hg (i : α) : g i ∈ s := by
    unfold g
    split
    · assumption
    · exact h₀
  have ht : Tendsto g l l :=
    tendsto_id.congr' (hm.mono (fun i hi => (if_pos (show i ∈ s from hi)).symm))
  obtain ⟨K,hK,u,w,hw,h₁,ht'⟩ := radWeak_two (A := fun i => radWeight (a (g i)))
    (B := fun i => radWeight (a (g i))) (fun y v => (ha y v).comp ht)
    (fun y v => (ha y v).comp ht) F hδ
  refine ⟨K,hK,g ∘ u,w,?_,?_,?_⟩
  · rw [radMass_mix _ _ hw]
    exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hg (u i)).1 (hw i)))
  · rw [radFreq_mix _ _ _ _ hw]
    exact (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hg (u i)).2 (hw i))).trans (by rw [← Finset.sum_mul,h₁,one_mul])
  · intro y hy
    rw [radWeight_mix _ _ hw]
    exact (ht' y hy).1.le
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {p : H →L[ℂ] H} {a : ι → H →L[ℂ] H}
  {M t δ θ c : ℝ}

omit [DecidableEq ι] in
theorem radFreq_reduce (hm : ∀ b ∈ R, j.mirror b ∈ commutantAlgebra R)
    (hj : j.J x = x) (ha : ∀ i, a i ∈ R)
    (hp : RadSlice (radWeight a) t p) (hpr : p ∈ R) (hr : 0 < r) (hr' : r ≤ M)
    (hδ : 0 < δ) (h₁ : ‖p x‖ ≤ 2*δ) (h₂ : ‖radWeight a x‖ ≤ t)
    (h₃ : c ≤ (∑ i, ‖a i x‖^2)) (h₄ : (∑ i, ‖radFreq j r x (a i)‖^2) ≤ δ)
    (h₅ : (8+(12*M^2+12)*t)*δ ≤ c/4)
    (h₆ : (2+4*(8+(12*M^2+12)*t))*δ ≤ θ) :
    c/4 ≤ (∑ i, ‖radCompress a p i x‖^2) ∧
      (∑ i, ‖radFreq j r x (radCompress a p i)‖^2) ≤ θ := by
  have ht := (norm_nonneg _).trans h₂
  have he : (6*r^2+6)*(‖p x‖*‖radWeight a x‖) ≤ (6*M^2+6)*(2*δ*t) := by
    gcongr
  have h := radFreq_cut hm hj ha hp hpr hr
  constructor
  · have h₇ : 0 ≤ r^2*radDist (star a) (star (radCompress a p)) x :=
      mul_nonneg (sq_nonneg _) (radDist_noneg _ _ _)
    linarith only [h,h₃,h₄,h₅,he,h₇,radMass_compare a (radCompress a p) x]
  · linarith only [h,h₄,h₆,he,radFreq_compare j r x a (radCompress a p)]

theorem radFreq_budget (hc : 0 < c) (hθ : 0 < θ) (ht : 0 ≤ t) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (8+(12*M^2+12)*t)*δ ≤ c/4 ∧
      (2+4*(8+(12*M^2+12)*t))*δ ≤ θ := by
  let K := 8+(12*M^2+12)*t
  have hk : 0 < K := by unfold K; positivity
  let δ := min 1 (min ((c/4)/K) (θ/(2+4*K)))
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hk).mp ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2+4*K by positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- Single-operator recovery under weak operator bounds. The same positive mass
threshold works for all positive multipliers up to `M` and all finite lengths. -/
theorem radFreq_weak_recover
    (hm : ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      j.mirror a ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hj : j.J x = x) (hx : ‖x‖ = 1) (hc : 0 < c) (L M : ℝ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (I : Type uI) [Fintype I] (α : Type uα) (l : Filter α) [l.NeBot]
        (a : α → I → H →L[ℂ] H), (∀ n i, a n i ∈ R) →
      ∀ A B : H →L[ℂ] H, ‖A‖ ≤ L → ‖B‖ ≤ L →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ i, star (a n i)*a n i) y⟫_ℂ) l (𝓝 ⟪v,A y⟫_ℂ)) →
      (∀ y v, Tendsto (fun n => ⟪v,(∑ i, a n i*star (a n i)) y⟫_ℂ) l (𝓝 ⟪v,B y⟫_ℂ)) →
      ∀ r : ℝ, 0 < r → r ≤ M →
      (∀ᶠ n in l, c ≤ (∑ i, ‖a n i x‖^2) ∧
        (∑ i, ‖radFreq j r x (a n i)‖^2) ≤ δ) →
      ∃ U ∈ R, ‖U‖ ≤ 1 ∧ m ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  classical
  intro R
  let t := 2+4*|L|
  have ht : 2 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 ≤ t := by linarith
  obtain ⟨m,hM,hrec⟩ := radFreq_recover (Set.isClosed_centralizer _) hm hj hx
    (show 0 < c/4 by positivity) t
  refine ⟨m,hM,?_⟩
  intro ε hε
  obtain ⟨δ,hd,hd',h₁,h₂⟩ := radFreq_budget hc
    (show 0 < (c/4)*ε^2/32 by positivity) ht' M
  refine ⟨δ,hd,?_⟩
  intro I _ α l _ a ha A B hA hB h₃ h₄ r hr hr' he
  obtain ⟨F,hF⟩ := radSlice_near ht (radWeak_size hA hB) hx hd hd'
  obtain ⟨K,hK,u,w,h₅,h₆,h₇⟩ := radFreq_weak_mix (radWeak_weight h₃ h₄) he F hd
  let b := radMix a u w
  have hb : ∀ i, b i ∈ R := radMix_mem ha u w
  obtain ⟨p,hp⟩ := radSlice_exists (radWeight_star b) t
  have hpr : p ∈ R := hp.mem (radWeight_mem hb)
  obtain ⟨h₈,h₉⟩ := hF _ _ hp (radWeight_star b) h₇
  obtain ⟨h₁₀,h₁₁⟩ := radFreq_reduce hm hj hb hp hpr hr hr' hd h₈ h₉ h₅ h₆ h₁ h₂
  exact hrec ε hε (K × I) _ (radCompress_mem hb hpr)
    (radCompress_col ht' hp) (radCompress_row ht' hp) h₁₀ r h₁₁
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

def radFreqMass (c L : ℝ) := c*((c/24)/(L^2+1))/8

theorem radFreqMass_pos {c : ℝ} (hc : 0 < c) (L : ℝ) : 0 < radFreqMass c L := by
  unfold radFreqMass
  positivity

theorem radFreq_recover_exact (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ a ∈ R, j.mirror a ∈ commutantAlgebra R)
    (hj : j.J x = x) (hx : ‖x‖ = 1) {c : ℝ} (hc : 0 < c) {L ε : ℝ} (hε : 0 < ε)
    {a : ι → H →L[ℂ] H} (ha : ∀ i, a i ∈ R)
    (hcol : ‖∑ i, star (a i)*a i‖ ≤ L) (hrow : ‖∑ i, a i*star (a i)‖ ≤ L)
    (hmass : c ≤ (∑ i, ‖a i x‖^2))
    (he : (∑ i, ‖radFreq j r x (a i)‖^2) ≤ c*ε^2/32) :
    ∃ U ∈ R, ‖U‖ ≤ 1 ∧ radFreqMass c L ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  let t := Real.sqrt ((c/24)/(L^2+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = (c/24)/(L^2+1) := Real.sq_sqrt (by positivity)
  have ht'' : t^2*(L^2+1) ≤ c/24 := by
    rw [ht',div_mul_cancel₀ _ (by positivity)]
  rw [radFreqMass,← ht']
  by_contra hn
  have h := radFreq_average hR hm hj hx r ha ht hε (show 0 < c*t^2/8 by positivity)
    hcol hrow hn
  apply (radFreq_numbers hc ht hε ht'').not_ge
  apply le_trans (mul_le_mul_of_nonneg_left hmass (by positivity)) (h.trans _)
  gcongr

def RadFreqSequence (R : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H) (x : H)
    (r m : ℝ) : Prop :=
  ∃ U : ℕ → H →L[ℂ] H, (∀ n, U n ∈ R) ∧ (∀ n, ‖U n‖ ≤ 1) ∧
    (∀ n, m ≤ ‖U n x‖^2) ∧
    Tendsto (fun n => ‖U n x-r • j.J (star (U n) x)‖) atTop (𝓝 0)

theorem radFreq_choose {m : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ U ∈ R, ‖U‖ ≤ 1 ∧ m ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε) :
    RadFreqSequence R j x r m := by
  obtain ⟨f,_,hf,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose U hu h₁ h₂ h₃ using fun n => h (f n) (hf n)
  exact ⟨U,hu,h₁,h₂,squeeze_zero (fun _ => norm_nonneg _) (fun n => (h₃ n).le) ht⟩
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {c L : ℝ} {N : Type*} {l : Filter N} [l.NeBot]
  {I : N → Type*} [∀ n, Fintype (I n)] {a : ∀ n, I n → H →L[ℂ] H}

theorem radFreq_sequence (hR : IsClosed (R : Set (H →L[ℂ] H)))
    (hm : ∀ b ∈ R, j.mirror b ∈ commutantAlgebra R)
    (hj : j.J x = x) (hx : ‖x‖ = 1) (hc : 0 < c)
    (ha : ∀ n i, a n i ∈ R)
    (hcol : ∀ᶠ n in l, ‖∑ i, star (a n i)*a n i‖ ≤ L)
    (hrow : ∀ᶠ n in l, ‖∑ i, a n i*star (a n i)‖ ≤ L)
    (hmass : ∀ᶠ n in l, c ≤ ∑ i, ‖a n i x‖^2)
    (he : Tendsto (fun n => ∑ i, ‖a n i x - r • j.J (star (a n i) x)‖^2) l (𝓝 0)) :
    RadFreqSequence R j x r (radFreqMass c L) := by
  classical
  apply radFreq_choose
  intro ε hε
  have hp := he.eventually_lt tendsto_const_nhds (show 0 < c*ε^2/32 by positivity)
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := (hcol.and (hrow.and (hmass.and hp))).exists
  exact radFreq_recover_exact hR hm hj hx hc hε (ha n) hn h₁ h₂ h₃.le

theorem StandardModular.radFreq_sequence (d : StandardModular R x)
    {B : StarSubalgebra ℂ (H →L[ℂ] H)} (hB : IsClosed (B : Set (H →L[ℂ] H)))
    (hBR : B ≤ R) (hx : ‖x‖ = 1) (hc : 0 < c)
    (ha : ∀ n i, a n i ∈ B)
    (hcol : ∀ᶠ n in l, ‖∑ i, star (a n i)*a n i‖ ≤ L)
    (hrow : ∀ᶠ n in l, ‖∑ i, a n i*star (a n i)‖ ≤ L)
    (hmass : ∀ᶠ n in l, c ≤ ∑ i, ‖a n i x‖^2)
    (he : Tendsto (fun n => ∑ i, ‖a n i x - r • d.j.J (star (a n i) x)‖^2) l (𝓝 0)) :
    RadFreqSequence B d.j x r (radFreqMass c L) :=
  PureSW.radFreq_sequence hB
    (fun b hb => commutant_iff.mpr fun _ ha => commutant_iff.mp
      (d.mirror_left b (hBR hb)) _ (hBR ha)) d.fixed hx hc ha hcol hrow hmass he
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- Testing the sum of both squares on finitely many vectors suffices. -/
theorem radFreq_local_recover
    (hm : ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      j.mirror a ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hj : j.J x = x) (hx : ‖x‖ = 1) (hc : 0 < c)
    {t ε : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (M : ℝ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : H →L[ℂ] H, ‖Y‖ ≤ t/2 →
      ∃ F : Finset H, ∀ (I : Type uI) [Fintype I]
        (a : I → H →L[ℂ] H), (∀ i, a i ∈ R) →
        (∀ y ∈ F, ‖radWeight a y-Y y‖ ≤ δ) →
        c ≤ (∑ i, ‖a i x‖^2) → ∀ r : ℝ, 0 < r → r ≤ M →
        (∑ i, ‖radFreq j r x (a i)‖^2) ≤ δ →
        ∃ U ∈ R, ‖U‖ ≤ 1 ∧ radFreqMass (c/4) t ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  classical
  intro R
  have ht' : 0 ≤ t := by linarith only [ht]
  obtain ⟨δ,hd,hd',h₁,h₂⟩ := radFreq_budget hc
    (show 0 < (c/4)*ε^2/32 by positivity) ht' M
  refine ⟨δ,hd,?_⟩
  intro Y hY
  obtain ⟨F,hF⟩ := radSlice_near ht hY hx hd hd'
  refine ⟨F,?_⟩
  intro I _ a ha he h₃ r hr hr' h₄
  obtain ⟨p,hp⟩ := radSlice_exists (radWeight_star a) t
  have hpr : p ∈ R := hp.mem (radWeight_mem ha)
  obtain ⟨h₅,h₆⟩ := hF _ _ hp (radWeight_star a) he
  obtain ⟨h₇,h₈⟩ := radFreq_reduce hm hj ha hp hpr hr hr' hd h₅ h₆ h₃ h₄ h₁ h₂
  exact radFreq_recover_exact (Set.isClosed_centralizer _) hm hj hx
    (show 0 < c/4 by positivity) hε (radCompress_mem ha hpr)
    (radCompress_col ht' hp) (radCompress_row ht' hp) h₇ h₈
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {S : Set (H →L[ℂ] H)} {c L : ℝ} {N : Type*} {l : Filter N} [l.NeBot]
  {I : N → Type*} [∀ n, Fintype (I n)] {α : N → Type*}
  {g : ∀ n, Filter (α n)} [∀ n, (g n).NeBot]
  {a : ∀ n, α n → I n → H →L[ℂ] H} {A₁ A₂ : N → H →L[ℂ] H}

/-- Recovery for a family with an outer filter of batches and an arbitrary
inner filter supplying the weakly convergent square sums in each batch. -/
theorem radFreq_weak_sequence
    (hm : ∀ b ∈ StarSubalgebra.centralizer ℂ S,
      j.mirror b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hj : j.J x = x)
    (hx : ‖x‖ = 1) (hc : 0 < c) (hr : 0 < r)
    (ha : ∀ n k i, a n k i ∈ StarSubalgebra.centralizer ℂ S)
    (hA : ∀ n, ‖A₁ n‖ ≤ L) (hB : ∀ n, ‖A₂ n‖ ≤ L)
    (hcol : ∀ n y v, Tendsto (fun k => ⟪v,(∑ i, star (a n k i)*a n k i) y⟫_ℂ)
      (g n) (𝓝 ⟪v,A₁ n y⟫_ℂ))
    (hrow : ∀ n y v, Tendsto (fun k => ⟪v,(∑ i, a n k i*star (a n k i)) y⟫_ℂ)
      (g n) (𝓝 ⟪v,A₂ n y⟫_ℂ))
    (hmass : ∀ᶠ n in l, ∀ᶠ k in g n, c ≤ ∑ i, ‖a n k i x‖^2)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, ∀ᶠ k in g n,
      (∑ i, ‖a n k i x-r • j.J (star (a n k i) x)‖^2) ≤ δ) :
    RadFreqSequence (StarSubalgebra.centralizer ℂ S) j x r
      (radFreqMass (c/4) (2+4*|L|)) := by
  apply radFreq_choose
  intro ε hε
  obtain ⟨δ,hd,h⟩ := radFreq_local_recover hm hj hx hc
    (show 2 ≤ 2+4*|L| from le_add_of_nonneg_right (by positivity)) hε r
  obtain ⟨n,hn,hn'⟩ := (hmass.and (he δ hd)).exists
  obtain ⟨F,hF⟩ := h _ (radWeak_size (hA n) (hB n))
  obtain ⟨K,hK,u,w,h₁,h₂,h₃⟩ := radFreq_weak_mix
    (j := j) (r := r) (x := x) (a := a n)
    (radWeak_weight (hcol n) (hrow n)) (hn.and hn') F hd
  exact hF (K × I n) _ (radMix_mem (ha n) u w) h₃ h₁ r hr le_rfl h₂

theorem StandardModular.radFreq_weak_sequence (d : StandardModular R x)
    (hBR : StarSubalgebra.centralizer ℂ S ≤ R)
    (hx : ‖x‖ = 1) (hc : 0 < c) (hr : 0 < r)
    (ha : ∀ n k i, a n k i ∈ StarSubalgebra.centralizer ℂ S)
    (hA : ∀ n, ‖A₁ n‖ ≤ L) (hB : ∀ n, ‖A₂ n‖ ≤ L)
    (hcol : ∀ n y v, Tendsto (fun k => ⟪v,(∑ i, star (a n k i)*a n k i) y⟫_ℂ)
      (g n) (𝓝 ⟪v,A₁ n y⟫_ℂ))
    (hrow : ∀ n y v, Tendsto (fun k => ⟪v,(∑ i, a n k i*star (a n k i)) y⟫_ℂ)
      (g n) (𝓝 ⟪v,A₂ n y⟫_ℂ))
    (hmass : ∀ᶠ n in l, ∀ᶠ k in g n, c ≤ ∑ i, ‖a n k i x‖^2)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, ∀ᶠ k in g n,
      (∑ i, ‖a n k i x-r • d.j.J (star (a n k i) x)‖^2) ≤ δ) :
    RadFreqSequence (StarSubalgebra.centralizer ℂ S) d.j x r
      (radFreqMass (c/4) (2+4*|L|)) :=
  PureSW.radFreq_weak_sequence
    (fun b hb => commutant_iff.mpr fun _ ha => commutant_iff.mp
      (d.mirror_left b (hBR hb)) _ (hBR ha)) d.fixed hx hc hr ha hA hB hcol hrow hmass he
end PureSW
end
