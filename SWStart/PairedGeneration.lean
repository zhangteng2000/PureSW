import SWStart.ModularFlow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem AzInput.add (hc : AzInput D F C S) (he : AzInput D F E S) :
    AzInput D F (C+E) S := by
  intro t
  obtain ⟨u,hu,hu'⟩ := hc t
  obtain ⟨v,hv,hv'⟩ := he t
  refine ⟨u+v,(StarSubalgebra.centralizer ℂ S).add_mem hu hv,?_⟩
  simp only [mul_add,add_mul,← hu',← hv',smul_sub,smul_add]
  abel

theorem AzInput.smul (hc : AzInput D F C S) (z : ℂ) : AzInput D F (z • C) S := by
  intro t
  obtain ⟨u,hu,hu'⟩ := hc t
  refine ⟨z • u,(StarSubalgebra.centralizer ℂ S).smul_mem hu z,?_⟩
  simp only [mul_smul_comm,smul_mul_assoc,← hu']
  module

theorem StandardModular.az_input
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) :
    AzInput (saDefect (StarSubalgebra.centralizer ℂ S) x) d.F (d.j.mirror b) S := by
  let R := StarSubalgebra.centralizer ℂ S
  have ext (a : H →L[ℂ] H) (ha : a ∈ commutantAlgebra R) (hs : star a = a) :
      AzInput (saDefect R x) d.F (d.j.mirror a) S := by
    let c := ((‖a‖+1 : ℝ) : ℂ)
    have hp : 0 < ‖a‖+1 := by positivity
    have hne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have e : star c = c := Complex.conj_ofReal _
    have ht : star (c⁻¹ • a) = c⁻¹ • a := by rw [star_smul,star_inv₀,e,hs]
    have hn : ‖c⁻¹ • a‖ ≤ 1 := by
      rw [norm_smul,norm_inv,show ‖c‖ = ‖a‖+1 by
        unfold c; rw [Complex.norm_real,Real.norm_of_nonneg hp.le],inv_mul_le_iff₀ hp]
      linarith
    have he := (d.azInput d.codense ((commutantAlgebra R).smul_mem ha c⁻¹) ht hn).smul c
    rwa [d.j.mirror_smul,star_inv₀,e,smul_inv_smul₀ hne] at he
  obtain ⟨a,ha,c,hc,hs,ht,rfl⟩ := sa_decompose hb
  rw [d.j.mirror_add,d.j.mirror_smul]
  exact (ext _ ha hs).add ((ext _ hc ht).smul _)

theorem StandardModular.coeff_mem
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (n : ℕ) :
    PureSW.azCoeff d.pair a n ∈ StarSubalgebra.centralizer ℂ S := by
  have h := d.az_input (d.mirror_left a ha)
  rw [d.j.twice] at h
  exact azCoeffMem d.pair (plane_square_injective d.dense d.codense) h n

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem comm_of_coeff (p : AzPair D F) (hi : Function.Injective (1-D*D : H →L[ℂ] H))
    (c : AzCalculus D F) (hb : ∀ n, Commute b (azCoeff p C n)) : Commute b C := by
  have he (s r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
      b * azApprox p C s r = azApprox p C s r * b := by
    have hu := azApproxSum p C s hr hr'
    apply (hu.mul_left b).unique
    convert hu.mul_right b using 1
    funext n
    rw [mul_smul_comm,smul_mul_assoc,(hb n).eq]
  suffices h : b * (c.U 0 * C * star (c.U 0)) = (c.U 0 * C * star (c.U 0)) * b by
    rwa [c.U_zero,star_one,one_mul,mul_one] at h
  apply azDenseTest c.dense
  rintro _ ⟨ρ,f,x,hρ,hρ',hf,rfl⟩ _ ⟨η,g,y,hη,hη',hg,rfl⟩
  apply azCommLimit (A := azApprox p C 0) (B := azApprox p (star C) 0)
  · exact azApproxTendsto p c C 0 hρ hρ' hf x
  · rw [star_mul,star_star,star_mul,← mul_assoc]
    exact azApproxTendsto p c (star C) 0 hη hη' hg y
  · filter_upwards [azEventually] with r hr
    exact ⟨he 0 r hr.1 hr.2,azApproxStar p hi C 0 hr.1 hr.2⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem StandardModular.coeff_zero (d : StandardModular R x) (a : H →L[ℂ] H) :
    azCoeff d.pair a 0 x = d.F (a x) := by
  have h := DFunLike.congr_fun (azCoeffZero d.pair a) x
  rw [sub_apply,mul_apply_eq_comp,(plane_unit R x).1,map_zero,sub_zero,
    mul_apply_eq_comp,d.root_fixed (plane_unit R x).1,mul_apply_eq_comp] at h
  exact h

theorem StandardModular.coeff_succ (d : StandardModular R x) (a : H →L[ℂ] H) (n : ℕ) :
    azCoeff d.pair a (n+1) x = -saDefect R x (azCoeff d.pair a n x) := by
  have h := DFunLike.congr_fun (azCoeffSucc d.pair a n) x
  rw [sub_apply,mul_apply_eq_comp,(plane_unit R x).1,map_zero,sub_zero,
    sub_apply,mul_apply_eq_comp,(plane_unit R x).1,map_zero,zero_sub,mul_apply_eq_comp] at h
  exact h

theorem StandardModular.reflect_coeff (d : StandardModular R x) (ha : a ∈ R) (n : ℕ) :
    d.j.J (azCoeff d.pair a n x) =
      (saDefect R x ^ n) ((1-saDefect R x) (star a x)) := by
  induction n with
  | zero =>
    rw [d.coeff_zero,d.jf,saDefect_left x ha,pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [d.coeff_succ,map_neg,d.jd,neg_neg,ih,pow_succ',mul_apply_eq_comp]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem StandardModular.shifted_coeff
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (n m : ℕ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ b ∈ R, (saDefect R x ^ n) (azCoeff d.pair a m x) = b x := by
  intro R
  induction n generalizing m with
  | zero => exact ⟨_,d.coeff_mem ha m,by rw [pow_zero,one_apply_eq_self]⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih (m+1)
    refine ⟨-b,R.neg_mem hb,?_⟩
    rw [d.coeff_succ,map_neg] at he
    rw [pow_succ,mul_apply_eq_comp,neg_apply,← he,neg_neg]

theorem StandardModular.double_coeff
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (n m : ℕ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ b ∈ R, d.j.J (azCoeff d.pair (azCoeff d.pair a m) n x) = b x := by
  intro R
  obtain ⟨b,hb,he⟩ := d.shifted_coeff (show star a ∈ R from star_mem ha) n m
  obtain ⟨c,hc,hf⟩ := d.shifted_coeff (show star a ∈ R from star_mem ha) (n+1) m
  refine ⟨_,R.smul_mem (R.sub_mem hb hc) ((-1:ℂ)^m),?_⟩
  rw [d.reflect_coeff (d.coeff_mem ha m),azCoeffStar d.pair
    (plane_square_injective d.dense d.codense),smul_apply,map_smul,map_smul,sub_apply,
    one_apply_eq_self,map_sub,← mul_apply_eq_comp (saDefect R x ^ n) (saDefect R x),← pow_succ,he,hf,smul_apply,sub_apply]

theorem StandardModular.pair_generates
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hb : ∀ a ∈ StarSubalgebra.centralizer ℂ S, ∀ c ∈ StarSubalgebra.centralizer ℂ S,
      d.j.J (a x) = c x → Commute b a)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) : Commute b a := by
  have h := plane_square_injective d.dense d.codense
  apply comm_of_coeff d.pair h d.m
  intro m
  apply comm_of_coeff d.pair h d.m
  intro n
  obtain ⟨c,hc,he⟩ := d.double_coeff ha n m
  exact hb _ (d.coeff_mem (d.coeff_mem ha m) n) c hc he

end PureSW
end
