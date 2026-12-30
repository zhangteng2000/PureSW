import SWStart.SupportedTrace
import SWStart.Rademacher

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

theorem radem_reflect {p : H →L[ℂ] H} (hp : p ∈ R) (hs : star p = p)
    (hi : p*p = p) :
    1-(p+p) ∈ R ∧ star (1-(p+p)) = 1-(p+p) ∧
      1-(p+p) ∈ unitary (H →L[ℂ] H) := by
  have h₁ : star (1-(p+p)) = 1-(p+p) := by rw [star_sub,star_one,star_add,hs]
  have h₂ : (1-(p+p))*(1-(p+p)) = 1 := by
    rw [sub_mul,one_mul,mul_sub,mul_one,mul_add,add_mul,hi]
    abel
  exact ⟨R.sub_mem R.one_mem (R.add_mem hp hp),h₁,by
    constructor <;> rw [h₁,h₂]⟩

theorem radem_reflect_dist {p q : H →L[ℂ] H} (hp : p ∈ R)
    (hs : star p = p) (hi : p*p = p)
    (hq : q ∈ commutantAlgebra R) (ht : star q = q) (hj : q*q = q) :
    ∃ w ∈ PairedActions R, ∀ y : H, dist (w y) y = 2 * dist (p y) (q y) := by
  obtain ⟨hu,_,hu'⟩ := radem_reflect hp hs hi
  obtain ⟨hv,hv',hv''⟩ := radem_reflect hq ht hj
  have hc := (commutant_iff.mp hv _ hu).symm
  refine ⟨_,⟨_,hu,hu',_,hv,hv'',rfl⟩,fun y => ?_⟩
  rw [← (paired_distances hu' hv'' hc y).1,hv',sub_apply,sub_apply,
    one_apply_eq_self,add_apply,add_apply,dist_eq_norm]
  have he : y-(p y+p y)-(y-(q y+q y)) = (2 : ℂ) • (q y-p y) := by
    rw [two_smul]
    abel
  rw [he,norm_smul,Complex.norm_ofNat,norm_sub_rev,dist_eq_norm]

theorem StableVec.radem_control {S : Set (H →L[ℂ] H)}
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) : RademControl (StarSubalgebra.centralizer ℂ S)
      (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x z := by
  intro ε hε
  by_contra! h
  have hd : PairDisplacement (StarSubalgebra.centralizer ℂ S) x z (8*(ε/16)) := by
    intro b hb
    obtain ⟨U,hu,V,hv,su,sv,bu,bv,h₁,h₂⟩ := h b hb
    rw [sub_apply,← dist_eq_norm] at h₁ h₂
    exact ⟨U,hu,su,bu,V,hv,sv,bv,h₁,by linarith⟩
  obtain ⟨t,ht,hh⟩ := hz (ε/8) (by positivity)
  obtain ⟨p,hp,hs,hi,q,hq,hs',hi',h₁,h₂⟩ :=
    proj_of_pair hx (by positivity) hd (t/2) (half_pos ht)
  obtain ⟨w,hw,he⟩ := radem_reflect_dist hp hs hi hq hs' hi'
  specialize hh w hw (by rw [he];linarith)
  rw [he] at hh
  linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

/-- Twice the real part. -/
def rademReal (a : H →L[ℂ] H) := a + star a

/-- Minus twice the imaginary part. -/
def rademImag (a : H →L[ℂ] H) := Complex.I • (a - star a)

theorem radem_real_sa (a : H →L[ℂ] H) : star (rademReal a) = rademReal a := by
  rw [rademReal,star_add,star_star,add_comm]

theorem radem_imag_sa (a : H →L[ℂ] H) : star (rademImag a) = rademImag a := by
  rw [rademImag,star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,
    neg_smul,← smul_neg,neg_sub]

theorem radem_real_mem {a : H →L[ℂ] H} (ha : a ∈ R) : rademReal a ∈ R :=
  R.add_mem ha (show star a ∈ R from star_mem ha)

theorem radem_imag_mem {a : H →L[ℂ] H} (ha : a ∈ R) : rademImag a ∈ R :=
  R.smul_mem (R.sub_mem ha (show star a ∈ R from star_mem ha)) _

theorem radem_pair_sq (a : H →L[ℂ] H) :
    rademReal a * rademReal a + rademImag a * rademImag a =
      (star a * a + a * star a) + (star a * a + a * star a) := by
  rw [rademImag,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  simp only [rademReal,add_mul,mul_add,sub_mul,mul_sub]
  abel

theorem radem_pair_dist (a b : H →L[ℂ] H) (y : H) :
    ‖(rademReal a - rademReal b) y‖^2 + ‖(rademImag a - rademImag b) y‖^2 =
      2 * (‖(a-b) y‖^2 + ‖(star a-star b) y‖^2) := by
  have h₁ : rademReal a - rademReal b = (a-b) + (star a-star b) := by
    unfold rademReal
    abel
  have h₂ : rademImag a - rademImag b = Complex.I • ((a-b) - (star a-star b)) := by
    unfold rademImag
    rw [← smul_sub]
    congr 1
    abel
  rw [h₁,h₂,add_apply,smul_apply,norm_smul,Complex.norm_I,one_mul,
    sub_apply (a-b),parallelogram_law_with_norm ℂ]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem radem_pair_bounds (a : ι → H →L[ℂ] H) {C : ℝ}
    (hc : ‖∑ i, star (a i)*a i‖ ≤ C) (hr : ‖∑ i, a i*star (a i)‖ ≤ C) :
    ‖∑ i, rademReal (a i)*rademReal (a i)‖ ≤ 4*C ∧
    ‖∑ i, rademImag (a i)*rademImag (a i)‖ ≤ 4*C := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let A := ∑ i, rademReal (a i)*rademReal (a i)
  let B := ∑ i, rademImag (a i)*rademImag (a i)
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro i _
    simpa only [radem_real_sa] using star_mul_self_nonneg (rademReal (a i))
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    simpa only [radem_imag_sa] using star_mul_self_nonneg (rademImag (a i))
  have he : ‖A+B‖ ≤ 4*C := by
    unfold A B
    rw [← Finset.sum_add_distrib]
    simp_rw [radem_pair_sq, Finset.sum_add_distrib]
    have h := norm_add_le (∑ i, star (a i)*a i) (∑ i, a i*star (a i))
    apply (norm_add_le _ _).trans
    linarith
  exact ⟨(CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_right hB) hA).trans he,
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_left hA) hB).trans he⟩

omit [DecidableEq ι] in
theorem radem_pair_sum (a b : ι → H →L[ℂ] H) (y : H) :
    (∑ i, ‖(rademReal (a i)-rademReal (b i)) y‖^2) +
      (∑ i, ‖(rademImag (a i)-rademImag (b i)) y‖^2) =
    2*((∑ i, ‖(a i-b i) y‖^2) + (∑ i, ‖(star (a i)-star (b i)) y‖^2)) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [radem_pair_dist, ← Finset.mul_sum, Finset.sum_add_distrib]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R P : StarSubalgebra ℂ (H →L[ℂ] H)} {x z : H}

/-- Uniform transfer for arbitrary columns, testing the column and its adjoint. -/
theorem RademControl.star_columns (hc : RademControl R P x z)
    (hR : IsClosed (R : Set (H →L[ℂ] H))) (hP : IsClosed (P : Set (H →L[ℂ] H)))
    (hcomm : ∀ a ∈ R, ∀ b ∈ P, Commute a b)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type*) [Fintype J] [DecidableEq J]
      (a b : J → H →L[ℂ] H), (∀ i, a i ∈ R) → (∀ i, b i ∈ P) →
      ‖∑ i, star (a i)*a i‖ ≤ C → ‖∑ i, a i*star (a i)‖ ≤ C →
      ‖∑ i, star (b i)*b i‖ ≤ C → ‖∑ i, b i*star (b i)‖ ≤ C →
      (∑ i, ‖(a i-b i) x‖^2) + (∑ i, ‖(star (a i)-star (b i)) x‖^2) ≤ δ →
      (∑ i, ‖(a i-b i) z‖^2) + (∑ i, ‖(star (a i)-star (b i)) z‖^2) < ε := by
  obtain ⟨δ,hd,hu⟩ := hc.columns hR hP hcomm (4*C) hε
  refine ⟨δ/2,half_pos hd,?_⟩
  intro J _ _ a b ha hb ca ra cb rb hx
  obtain ⟨hr,hi⟩ := radem_pair_bounds a ca ra
  obtain ⟨hr',hi'⟩ := radem_pair_bounds b cb rb
  have hsum :
      (∑ i, ‖(rademReal (a i)-rademReal (b i)) x‖^2) +
      (∑ i, ‖(rademImag (a i)-rademImag (b i)) x‖^2) ≤ δ := by
    rw [radem_pair_sum a b x]
    linarith only [hx]
  have h₁ := hu J (fun i => rademReal (a i)) (fun i => rademReal (b i))
    (fun i => radem_real_mem (ha i)) (fun i => radem_real_mem (hb i))
    (fun i => radem_real_sa _) (fun i => radem_real_sa _) hr hr'
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hsum)
  have h₂ := hu J (fun i => rademImag (a i)) (fun i => rademImag (b i))
    (fun i => radem_imag_mem (ha i)) (fun i => radem_imag_mem (hb i))
    (fun i => radem_imag_sa _) (fun i => radem_imag_sa _) hi hi'
    ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hsum)
  have he := add_lt_add h₁ h₂
  rw [radem_pair_sum a b z] at he
  linarith only [he]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {x z : H} {S : Set (H →L[ℂ] H)}

/-- The self-adjoint displacement criterion applied to general finite columns. -/
theorem StableVec.paired_columns
    (hz : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z)
    (hx : ‖x‖ = 1) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type*) [Fintype J] [DecidableEq J]
      (a b : J → H →L[ℂ] H), (∀ i, a i ∈ R) → (∀ i, b i ∈ commutantAlgebra R) →
      ‖∑ i, star (a i)*a i‖ ≤ C → ‖∑ i, a i*star (a i)‖ ≤ C →
      ‖∑ i, star (b i)*b i‖ ≤ C → ‖∑ i, b i*star (b i)‖ ≤ C →
      (∑ i, ‖(a i-b i) x‖^2) + (∑ i, ‖(star (a i)-star (b i)) x‖^2) ≤ δ →
      (∑ i, ‖(a i-b i) z‖^2) + (∑ i, ‖(star (a i)-star (b i)) z‖^2) < ε :=
  (hz.radem_control hx).star_columns (Set.isClosed_centralizer _)
    (Set.isClosed_centralizer _) (fun a ha b hb => (commutant_iff.mp hb a ha).symm)
    C hε

end PureSW
end
