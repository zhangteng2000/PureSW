import SWStart.BetaAction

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

theorem BetaSource.asymptotic (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hf : RadNormal 𝓑 d.j x e (Real.exp t) K f) (y : H) :
    Tendsto (fun n => (a*f n-f n*h.act t a) y) atTop (𝓝 0) :=
  (h.link t ha).strong d.codense (fun _ hu => (show _ ∈ 𝓑 from hu).1)
    ha.1 (h.mem t ha).1 hf y

theorem BetaSource.map_mul (h : BetaSource d e) (t : ℝ)
    (ha : a ∈ 𝓑) (hb : b ∈ 𝓑) : h.act t (a*b)=h.act t a * h.act t b := by
  obtain ⟨K,f,hf⟩ := h.normal t
  have hm : (1-e)*(h.act t a * h.act t b)=(1-e)*(a*b) := by
    have h₀ : (1-e)*a=a*(1-e) := by
      rw [sub_mul,one_mul,mul_sub,mul_one,(h.central.comm _ ha).eq]
    rw [← mul_assoc,h.outside _ ha,← mul_assoc,h₀,mul_assoc,mul_assoc,h.outside _ hb]
  apply h.eq_of_limit ((𝓑).mul_mem ha hb) hm hf
  intro y z
  have h' : ∀ᶠ n in (atTop : Filter ℕ), ‖star (f n)‖ ≤ K :=
    Eventually.of_forall fun n => by rw [norm_star]; exact hf.bound n
  have hg := (a.continuous.tendsto 0).comp (h.asymptotic hb hf y)
  rw [map_zero] at hg
  have hd := tendsto_clm_zero h' hg
  have ht := ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hd).add
    (h.sandwich ha hf (h.act t b y) z)
  simpa only [Function.comp_apply,map_zero,inner_zero_right,zero_add,sub_apply,
    mul_apply_eq_comp,map_sub,inner_sub_right,sub_add_cancel] using ht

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

theorem BetaSource.corner_J (h : BetaSource d e) (ha : a ∈ 𝓑) :
    e (d.j.J (a x)) = d.j.J (e (a x)) := by
  have hc := (commutant_iff.mp (d.mirror_left e h.central.mem.1) _ ha.1).eq
  have hi : d.j.mirror e x = e x := by
    change d.j.J (e (d.j.J x)) = _
    rw [d.fixed,d.radCentral_fixed h.unit h.central.toRadCentral]
  have hw : d.j.J (e (d.j.J (a x))) = e (a x) := by
    change d.j.mirror e (a x) = _
    rw [← mul_apply_eq_comp,hc,mul_apply_eq_comp,hi,← mul_apply_eq_comp,
      (h.central.comm _ ha).eq.symm,mul_apply_eq_comp]
  rw [← hw,d.j.invol]

theorem BetaSource.act_gap (h : BetaSource d e) (ha : a ∈ 𝓑)
    (hf : RadNormal 𝓑 d.j x e (Real.exp t) K f) :
    Tendsto (fun n => Real.exp t • d.j.right (f n) (a x) -
      f n (h.act t a x)) atTop (𝓝 0) := by
  have hs := ((h.link t ha).on_sequence hf).sub
    ((a.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hf.freq))
  rw [map_zero,sub_zero] at hs
  apply hs.congr'
  filter_upwards with n
  have hc := (commutant_iff.mp (d.right_mem (hf.mem n).1) _ ha.1).eq
  change (a*f n-f n*h.act t a) x - a (radFreq d.j (Real.exp t) x (f n)) = _
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,radFreq,← d.right_unit,map_sub,
    ← Complex.coe_smul,_root_.map_smul,← mul_apply_eq_comp a (d.j.right _),← hc,
    mul_apply_eq_comp,Complex.coe_smul]
  abel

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
theorem beta_norm_of_gap {U V : ℕ → H}
    (hU : Tendsto (fun n => ‖U n‖^2) atTop (𝓝 (‖y‖^2)))
    (hV : Tendsto (fun n => ‖V n‖^2) atTop (𝓝 (‖z‖^2)))
    (hgap : Tendsto (fun n => U n - V n) atTop (𝓝 0)) : ‖y‖=‖z‖ := by
  have hu := hU.sqrt
  have hv := hV.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at hu hv
  have hg := hgap.norm
  rw [norm_zero] at hg
  have hh : |‖y‖ - ‖z‖| ≤ 0 := le_of_tendsto_of_tendsto' (hu.sub hv).abs hg
    (fun n => abs_norm_sub_norm_le _ _)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

theorem beta_projection_norm (he : RadCentralProj B e) (y : H) :
    ‖(1-e) y‖^2 = ‖y‖^2 - ‖e y‖^2 := by
  rw [← qv_one y,← qv_proj he.self he.idem y,← qv_sub]
  symm
  apply qv_proj
  · rw [star_sub,star_one,he.self]
  · rw [sub_mul,one_mul,mul_sub,mul_one,he.idem,sub_self,sub_zero]

theorem beta_norm_right (hf : RadNormal B j x e r K f) (he : RadCentralProj B e)
    (hr : r ≠ 0) (y : H) :
    Tendsto (fun n => ‖r • j.right (f n) y‖^2) atTop (𝓝 (‖e (j.J y)‖^2)) := by
  have hc := (hf.row_energy he (j.J y)).const_mul (r^2)
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hr)] at hc
  apply hc.congr'
  filter_upwards with n
  change _ = ‖r • j.J (star (f n) (j.J y))‖^2
  rw [norm_real_sq,j.norm]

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

theorem BetaSource.norm_unit (h : BetaSource d e) (t : ℝ) (ha : a ∈ 𝓑) :
    ‖h.act t a x‖ = ‖a x‖ := by
  obtain ⟨K,f,hf⟩ := h.normal t
  have hu := beta_norm_right hf h.central (Real.exp_pos _).ne' (a x)
  have hv := hf.column_energy h.central (h.act t a x)
  have he := beta_norm_of_gap hu hv (h.act_gap ha hf)
  rw [h.corner_J ha,d.j.norm] at he
  have hc : ‖(1-e) (h.act t a x)‖^2 = ‖(1-e) (a x)‖^2 := by
    rw [← mul_apply_eq_comp,h.outside _ ha,mul_apply_eq_comp]
  rw [beta_projection_norm h.central,beta_projection_norm h.central,he] at hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_left_inj.mp hc)

end PureSW
end
