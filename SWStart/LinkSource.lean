import SWStart.StrongLink
import SWStart.Normalization
import SWStart.FreqMass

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

theorem FreqLink.change_left (he : RadCentralProj B e) (ha : a ∈ B) (hu : u ∈ B)
    (h : FreqLink B j x e r a b) (hue : e*a=e*u) : FreqLink B j x e r u b := by
  intro K ε hε
  obtain ⟨δ,hδ,hc⟩ := h K ε hε
  refine ⟨δ,hδ,fun T hT ht hn hf => ?_⟩
  have hm : u*T=a*T := by
    calc
      _ = u*(e*T) := by rw [ht]
      _ = _ := by rw [← mul_assoc,← (he.comm _ hu).eq,← hue,(he.comm _ ha).eq,mul_assoc,ht]
  rw [hm]
  exact hc _ hT ht hn hf

theorem FreqLink.change_right (he : RadCentralProj B e)
    (h : FreqLink B j x e r a b) (hue : e*b=e*u) : FreqLink B j x e r a u := by
  intro K ε hε
  obtain ⟨δ,hδ,hc⟩ := h K ε hε
  refine ⟨δ,hδ,fun T hT ht hn hf => ?_⟩
  have ht' := (he.comm _ hT).eq.symm.trans ht
  have hm : T*u=T*b := by
    calc
      _ = (T*e)*u := by rw [ht']
      _ = _ := by rw [mul_assoc,← hue,← mul_assoc,ht']
  rw [hm]
  exact hc _ hT ht hn hf

theorem FreqLink.limit (he : RadCentralProj 𝓑 e)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑)
    (h : FreqLink 𝓑 d.j x e r a b) (hf : RadNormal 𝓑 d.j x e r K f) :
    RadWOT atTop (fun n => star (f n)*a*f n) (e*b) :=
  (h.change_right he (show e*b=e*(e*b) by rw [← mul_assoc,he.idem])).sandwich
    d.codense (fun _ hu => (show _ ∈ 𝓑 from hu).1) ha.1
    ((𝓜).mul_mem he.mem.1 hb.1) (by rw [← mul_assoc,he.idem]) hf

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

theorem FreqLink.flip (he : RadCentralProj 𝓑 e) (hx : ‖x‖=1)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑)
    (h : FreqLink 𝓑 d.j x e r a b) (hf : RadNormal 𝓑 d.j x e r K f) (hrs : r*s=1) :
    FreqLink 𝓑 d.j x e s b a := by
  have hl := (h.limit he ha hb hf).mono alongNat_le
  have ht := d.link_of_limit hx ha hf hl hrs
  exact ht.change_left he ((𝓑).mul_mem he.mem hb) hb (by rw [← mul_assoc,he.idem])

theorem StandardModular.link_exists
    (d : StandardModular 𝓜 x) (hx : ‖x‖=1)
    (he : RadCentralProj 𝓑 e) (hf : RadNormal 𝓑 d.j x e r K f)
    (hr : 0<r) (ha : a ∈ 𝓑) :
    ∃ b ∈ 𝓑, (1-e)*b=(1-e)*a ∧ FreqLink 𝓑 d.j x e r a b := by
  have hw : ∃ v ∈ 𝓑, RadWOT alongNat (fun n => star (f n)*a*f n) v := by
    have hn := hf.mem
    rw [stableAlgebra_centralizer S x] at ha hn ⊢
    exact sandwich_limit hn hf.bound ha
  obtain ⟨v,hv,hw⟩ := hw
  have hb := (𝓑).mul_mem ((𝓑).sub_mem (𝓑).one_mem he.mem) ha
  have ht := (𝓑).add_mem ((𝓑).mul_mem he.mem hv) hb
  refine ⟨_,ht,?_,?_⟩
  · rw [mul_add,← mul_assoc,sub_mul,one_mul,he.idem,sub_self,zero_mul,zero_add,
      ← mul_assoc,sub_mul,one_mul,mul_sub,mul_one,he.idem,sub_self,sub_zero]
  have hh := d.link_of_limit hx ha hf hw (mul_inv_cancel₀ hr.ne')
  have heq : e*v=e*(e*v+(1-e)*a) := by
    rw [mul_add,← mul_assoc,he.idem,← mul_assoc e,mul_sub,mul_one,he.idem,
        sub_self,zero_mul,add_zero]
  exact (hh.change_left he hv ht heq).flip he hx ht ha (hf.adjoint he hr) (inv_mul_cancel₀ hr.ne')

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

structure BetaSource (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (e : H →L[ℂ] H) : Prop where
  unit : ‖x‖=1
  central : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e
  supply : ∀ c : ℝ, ∃ K : ℝ, ∀ t : ℝ, c ≤ t →
    ∃ f, RadNormal (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) d.j x e (Real.exp t) K f

theorem RadCentralProj.freq_proj (h : RadCentralProj B e) : FreqCenterProj B e :=
  ⟨h.mem,commutant_iff.mpr h.comm,h.self,h.idem⟩

theorem FreqCenterProj.rad_proj (h : FreqCenterProj B e) : RadCentralProj B e :=
  ⟨⟨h.mem,h.sa,commutant_iff.mp h.com⟩,h.sq⟩

theorem StandardModular.beta_source [SeparableSpace H] (d : StandardModular 𝓜 x)
    (hx : ‖x‖=1) (he : FreqCenterProj 𝓑 e)
    (hs : ∀ r : ℝ, 0<r → ∀ L : ℝ, (r⁻¹)^2<L → FreqSeeds 𝓑 d.j x e r L) :
    BetaSource d e := by
  refine ⟨hx,he.rad_proj,fun c => ?_⟩
  let L := (Real.exp (-c))^2+1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨radNormalBound (freqCenterMass L),fun t hct => ?_⟩
  have ht : ((Real.exp t)⁻¹)^2 < L := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hct)
    rw [← Real.exp_neg]
    exact lt_add_of_le_of_pos (pow_le_pow_left₀ (Real.exp_pos _).le h 2) one_pos
  apply d.radNormal hx (Real.exp_pos _) (freqCenterMass_pos hL) he.rad_proj
  intro z hz hez hn
  obtain ⟨v,hv,hb,hp,hm,hf⟩ := d.freq_mass_sequence hx (Real.exp_pos _) hL
    (hs _ (Real.exp_pos _) _ ht) hz.freq_proj hez hn
  exact ⟨v,hv,hp,hb,hm,hf⟩

end PureSW
end
