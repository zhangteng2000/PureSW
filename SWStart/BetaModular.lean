import SWStart.BetaAction
import SWStart.NormalLocal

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

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable (h : BetaSource d e)

variable {m : StandardModular R x}

def StandardModular.spin (m : StandardModular R x) (t : ℝ) (a : H →L[ℂ] H) :=
  m.m.U t * a * star (m.m.U t)

theorem StandardModular.spin_apply (m : StandardModular R x) (t : ℝ) (a : H →L[ℂ] H) :
    m.spin t a x = m.m.U t (a x) := by
  rw [spin,mul_apply_eq_comp,mul_apply_eq_comp,m.m.star_U,m.U_fixed]

theorem StandardModular.spin_star (m : StandardModular R x) (t : ℝ) (a : H →L[ℂ] H) :
    star (m.spin t a) = m.spin t (star a) := by
  rw [spin,spin,star_mul,star_mul,star_star,mul_assoc]

theorem StandardModular.spin_mul (m : StandardModular R x) (t : ℝ) (a b : H →L[ℂ] H) :
    m.spin t (a*b) = m.spin t a * m.spin t b := by
  have hm (u : H →L[ℂ] H) : star (m.m.U t) * (m.m.U t * u)=u := by
    rw [← mul_assoc,(m.m.unitary t).1,one_mul]
  simp only [spin,mul_assoc,hm]

theorem StandardModular.spin_undo (m : StandardModular R x) (t : ℝ) (a : H →L[ℂ] H) :
    m.spin t (m.spin (-t) a)=a := by
  have h : m.m.U (-t) = star (m.m.U t) := (m.m.star_U _).symm
  rw [spin,spin,h,star_star,← mul_assoc,← mul_assoc,(m.m.unitary t).2,one_mul,
    mul_assoc,(m.m.unitary t).2,mul_one]

theorem StandardModular.spin_freq (m : StandardModular R x) (t r : ℝ) (a : H →L[ℂ] H) :
    ‖radFreq m.j r x (m.spin t a)‖ = ‖radFreq m.j r x a‖ := by
  rw [radFreq,radFreq,m.spin_apply,m.spin_star,m.spin_apply,m.J_U,
    ← Complex.coe_smul,← _root_.map_smul,Complex.coe_smul,← map_sub,
    unitary_preserves_norm (m.m.unitary t)]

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

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable (h : BetaSource d e)

variable {m : StandardModular R x}

theorem BetaSource.spin_e (h : BetaSource d e) (t : ℝ) : d.spin t e=e := by
  rw [StandardModular.spin,(d.radCentral_flow h.unit h.central.toRadCentral t).eq,
    mul_assoc,(d.m.unitary t).2,mul_one]

theorem BetaSource.spin_out (h : BetaSource d e) (t : ℝ) (a : H →L[ℂ] H) :
    (1-e)*d.spin t a=d.spin t ((1-e)*a) := by
  have hi : d.spin t (1-e)=1-e := by
    rw [StandardModular.spin,mul_sub,mul_one,sub_mul,(d.m.unitary t).2]
    exact congrArg (fun y => 1-y) (h.spin_e t)
  rw [d.spin_mul,hi]

theorem BetaSource.spin_link (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) (p : ℝ) :
    FreqLink 𝓑 d.j x e (Real.exp t) (d.spin p a) (d.spin p (h.act t a)) := by
  intro K ε hε
  obtain ⟨δ,hδ,hl⟩ := h.link t ha K ε hε
  refine ⟨δ,hδ,fun T hT het hn hh => ?_⟩
  have hm : d.spin (-p) T ∈ 𝓑 := d.stable_conjugate _ _ hT
  have hp : e*d.spin (-p) T=d.spin (-p) T := by
    calc
      _ = d.spin (-p) e * d.spin (-p) T := by rw [h.spin_e]
      _ = _ := by rw [← d.spin_mul,het]
  have hk : ‖d.spin (-p) T‖ ≤ K := by
    rw [StandardModular.spin,CStarRing.norm_mul_mem_unitary _ (star_unitary_mem (d.m.unitary _)),
      CStarRing.norm_mem_unitary_mul _ (d.m.unitary _)]
    exact hn
  have hi := hl _ hm hp hk ((d.spin_freq _ _ _).trans_lt hh)
  rw [← unitary_preserves_norm (d.m.unitary p),← d.spin_apply] at hi
  have hs (u v : H →L[ℂ] H) : d.spin p (u-v) = d.spin p u-d.spin p v := by
    rw [StandardModular.spin,mul_sub,sub_mul]
    rfl
  rwa [hs,d.spin_mul,d.spin_mul,d.spin_undo] at hi

theorem BetaSource.spin (h : BetaSource d e) (t p : ℝ) (ha : a ∈ 𝓑) :
    h.act t (d.spin p a) = d.spin p (h.act t a) := by
  apply h.eq_of_link (d.stable_conjugate _ _ ha) (d.stable_conjugate _ _ (h.mem t ha)) _
    (h.spin_link t ha p)
  change (1-e)*d.spin p (h.act t a)=(1-e)*d.spin p a
  rw [h.spin_out,h.spin_out,h.outside _ ha]

end PureSW
end
