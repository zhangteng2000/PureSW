import SWStart.LinkSource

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

theorem BetaSource.normal (h : BetaSource d e) (t : ℝ) :
    ∃ K f, RadNormal 𝓑 d.j x e (Real.exp t) K f := by
  obtain ⟨K,hK⟩ := h.supply t
  exact ⟨K,hK _ le_rfl⟩

theorem BetaSource.exists_act (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    ∃ b ∈ 𝓑, (1-e)*b=(1-e)*a ∧ FreqLink 𝓑 d.j x e (Real.exp t) a b := by
  obtain ⟨_,_,hf⟩ := h.normal t
  exact d.link_exists h.unit h.central hf (Real.exp_pos _) ha

open Classical in
def BetaSource.act (h : BetaSource d e) (t : ℝ) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  if ha : a ∈ 𝓑 then (h.exists_act t ha).choose else 0

theorem BetaSource.spec (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    h.act t a ∈ 𝓑 ∧ (1-e)*h.act t a=(1-e)*a ∧
      FreqLink 𝓑 d.j x e (Real.exp t) a (h.act t a) := by
  classical
  rw [BetaSource.act,dite_eq_left ha]
  exact (h.exists_act t ha).choose_spec

theorem BetaSource.mem (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    h.act t a ∈ 𝓑 := (h.spec t ha).1

theorem BetaSource.outside (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    (1-e)*h.act t a=(1-e)*a := (h.spec t ha).2.1

theorem BetaSource.link (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    FreqLink 𝓑 d.j x e (Real.exp t) a (h.act t a) := (h.spec t ha).2.2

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

omit [CompleteSpace H] in
theorem beta_split {u v e : H →L[ℂ] H} (h₁ : e*u=e*v)
    (h₂ : (1-e)*u=(1-e)*v) : u=v := by
  rw [sub_mul,sub_mul,one_mul,one_mul,h₁] at h₂
  exact sub_left_inj.mp h₂

theorem BetaSource.sandwich (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hf : RadNormal 𝓑 d.j x e (Real.exp t) K f) :
    RadWOT atTop (fun n => star (f n)*a*f n) (e*h.act t a) :=
  (h.link t ha).limit h.central ha (h.mem t ha) hf

theorem BetaSource.eq_of_link (h : BetaSource d e)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) (he : (1-e)*b=(1-e)*a)
    (hl : FreqLink 𝓑 d.j x e (Real.exp t) a b) : h.act t a=b := by
  obtain ⟨_,_,hf⟩ := h.normal t
  exact beta_split ((h.sandwich ha hf).unique (hl.limit h.central ha hb hf))
    ((h.outside t ha).trans he.symm)

theorem BetaSource.eq_of_limit (h : BetaSource d e)
    (ha : a ∈ 𝓑) (he : (1-e)*b=(1-e)*a)
    (hf : RadNormal 𝓑 d.j x e (Real.exp t) K f)
    (hl : RadWOT atTop (fun n => star (f n)*a*f n) (e*b)) : h.act t a=b :=
  beta_split ((h.sandwich ha hf).unique hl) ((h.outside t ha).trans he.symm)

theorem BetaSource.at_zero (h : BetaSource d e) (ha : a ∈ 𝓑) : h.act 0 a=a := by
  apply h.eq_of_link ha ha rfl
  rw [Real.exp_zero]
  exact d.link_one h.unit ha e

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

theorem BetaSource.act_add (h : BetaSource d e) (t p : ℝ)
    (ha : a ∈ 𝓑) : h.act (t+p) a = h.act p (h.act t a) := by
  obtain ⟨_,_,hf⟩ := h.normal t
  have hl := h.link (t+p) ha
  rw [Real.exp_add] at hl
  have hh := d.link_product hl hf ((h.sandwich ha hf).mono alongNat_le)
  have hm := h.mem t ha
  symm
  apply h.eq_of_link hm (h.mem _ ha)
  · rw [h.outside _ ha,h.outside _ ha]
  exact hh.change_left h.central ((𝓑).mul_mem h.central.mem hm) hm
    (by rw [← mul_assoc,h.central.idem])

theorem BetaSource.cancel (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) : h.act (-t) (h.act t a)=a := by
  rw [← h.act_add _ _ ha,add_neg_cancel,h.at_zero ha]

theorem BetaSource.central_fix (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) (hc : ∀ u ∈ 𝓑, Commute a u) : h.act t a=a := by
  apply h.eq_of_link ha ha rfl
  intro K ε hε
  refine ⟨1,one_pos,fun T hT _ _ _ => ?_⟩
  rw [(hc _ hT).eq,sub_self,zero_apply,norm_zero]
  exact hε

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

theorem BetaSource.map_add (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) : h.act t (a+b)=h.act t a + h.act t b := by
  obtain ⟨_,_,hf⟩ := h.normal t
  apply h.eq_of_limit ((𝓑).add_mem ha hb) _ hf
  · rw [mul_add]
    exact ((h.sandwich ha hf).add (h.sandwich hb hf)).congr fun n =>
      by simp only [mul_add,add_mul]
  rw [mul_add,mul_add,h.outside _ ha,h.outside _ hb]

theorem BetaSource.map_smul (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) (c : ℂ) : h.act t (c • a)=c • h.act t a := by
  obtain ⟨_,_,hf⟩ := h.normal t
  apply h.eq_of_limit ((𝓑).smul_mem ha c) _ hf
  · intro y z
    simpa only [mul_smul_comm,smul_mul_assoc,smul_apply,inner_smul_right]
      using ((h.sandwich ha hf) y z).const_mul c
  rw [mul_smul_comm,mul_smul_comm,h.outside _ ha]

theorem BetaSource.map_star (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) : h.act t (star a)=star (h.act t a) := by
  obtain ⟨_,_,hf⟩ := h.normal t
  apply h.eq_of_limit (star_mem ha) _ hf
  · have ht := (h.sandwich ha hf).star_limit
    rw [star_mul,h.central.self,← (h.central.comm _ (star_mem (h.mem t ha))).eq] at ht
    exact ht.congr fun n => by simp only [star_mul,star_star,mul_assoc]
  have ht := congrArg star (h.outside t ha)
  rw [star_mul,star_mul,star_sub,star_one,h.central.self,mul_sub,mul_one,
    mul_sub,mul_one,← (h.central.comm _ (star_mem (h.mem t ha))).eq,
    ← (h.central.comm _ (star_mem ha)).eq] at ht
  rwa [sub_mul,one_mul,sub_mul,one_mul]

end PureSW
end
