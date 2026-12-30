import SWStart.KrausGenerate

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
variable {ι : Type*} [Fintype ι] {v : ι → H →L[ℂ] H}

theorem krAverage_add (v : ι → H →L[ℂ] H) (a b : H →L[ℂ] H) :
    krAverage v (a+b)=krAverage v a+krAverage v b := by
  simp only [krAverage,mul_add,add_mul,Finset.sum_add_distrib]

theorem krAverage_smul (v : ι → H →L[ℂ] H) (c : ℂ) (a : H →L[ℂ] H) :
    krAverage v (c • a)=c • krAverage v a := by
  simp only [krAverage,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem krAverage_sub (v : ι → H →L[ℂ] H) (a b : H →L[ℂ] H) :
    krAverage v (a-b)=krAverage v a-krAverage v b := by
  simp only [krAverage,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem krAverage_mem (hv : ∀ i, v i ∈ R) (ha : a ∈ R) : krAverage v a ∈ R :=
  R.sum_mem (fun i _ => R.mul_mem (R.mul_mem
    (show star (v i) ∈ R from star_mem (hv i)) ha) (hv i))

theorem kr_sum_norm_sq (hu : (∑ i,star (v i)*v i)=1) (z : H) :
    ∑ i, ‖v i z‖^2=‖z‖^2 := by
  have hsq (w : H) : (⟪w,w⟫_ℂ).re=‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  simpa only [Complex.re_sum,hsq] using congrArg Complex.re (kr_sum_inner hu z z)

theorem krAverage_schwarz (hu : (∑ i,star (v i)*v i)=1)
    (a : H →L[ℂ] H) (z : H) :
    ‖krAverage v a z‖^2 ≤ ∑ i, ‖a (v i z)‖^2 := by
  let u := krAverage v a z
  have h₀ : 0≤∑ i, ‖v i u-a (v i z)‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hre (c : ℂ) : RCLike.re c=c.re := rfl
  have hsq : (⟪u,krAverage v a z⟫_ℂ).re=‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simp only [norm_sub_sq (𝕜 := ℂ),hre] at h₀
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,kr_sum_norm_sq hu,
    ← Finset.mul_sum,← Complex.re_sum,← krAverage_pair,hsq] at h₀
  change ‖u‖^2 ≤ _
  linarith

theorem krAverage_bound (hu : (∑ i,star (v i)*v i)=1) (a : H →L[ℂ] H) :
    ‖krAverage v a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  apply (krAverage_schwarz hu a z).trans
  rw [mul_pow,← kr_sum_norm_sq hu z,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2

theorem krAverage_contract (hu : (∑ i,star (v i)*v i)=1)
    (h : ⟪x,krAverage v (star a*a) x⟫_ℂ=⟪x,(star a*a) x⟫_ℂ) :
    ‖krAverage v a x‖≤‖a x‖ := by
  have hsq (w : H) : (⟪w,w⟫_ℂ).re=‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply (krAverage_schwarz hu a x).trans
  rw [krAverage_pair] at h
  simp only [mul_apply_eq_comp,← adj_pair] at h
  exact le_of_eq (by simpa only [Complex.re_sum,hsq] using congrArg Complex.re h)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
/-- The three conditions are a finite Kraus representation, unitality, and preservation of the vector state. -/
structure KrMean (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    (Φ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop where
  repr : ∃ (ι : Type) (_ : Fintype ι) (v : ι → H →L[ℂ] H),
    (∀ i, v i ∈ R) ∧ (∑ i,star (v i)*v i)=1 ∧ Φ=krAverage v
  invariant : ∀ a ∈ R, ⟪x,Φ a x⟫_ℂ=⟪x,a x⟫_ℂ

variable {Φ Ψ : (H →L[ℂ] H) → H →L[ℂ] H}

theorem kr_identity (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    KrMean R x id := by
  refine ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => one_mem _,by simp,?_⟩,fun _ _ => rfl⟩
  funext a
  simp [krAverage]

theorem KrMean.mem (h : KrMean R x Φ) (ha : a ∈ R) : Φ a ∈ R := by
  obtain ⟨ι,_,v,hv,_,rfl⟩ := h.repr
  exact krAverage_mem hv ha

theorem KrMean.bound (h : KrMean R x Φ) (a : H →L[ℂ] H) : ‖Φ a‖≤‖a‖ := by
  obtain ⟨ι,_,v,_,hu,rfl⟩ := h.repr
  exact krAverage_bound hu a

theorem KrMean.add (h : KrMean R x Φ) (a b : H →L[ℂ] H) : Φ (a+b)=Φ a+Φ b := by
  obtain ⟨ι,_,v,_,_,rfl⟩ := h.repr
  exact krAverage_add v _ _

theorem KrMean.smul (h : KrMean R x Φ) (c : ℂ) (a : H →L[ℂ] H) :
    Φ (c • a)=c • Φ a := by
  obtain ⟨ι,_,v,_,_,rfl⟩ := h.repr
  exact krAverage_smul v _ _

theorem KrMean.contract (h : KrMean R x Φ) (ha : a ∈ R) :
    ‖Φ a x‖≤‖a x‖ := by
  obtain ⟨ι,_,v,_,hu,rfl⟩ := h.repr
  exact krAverage_contract hu (h.invariant _ (mul_mem (star_mem ha) ha))

theorem KrMean.dist (h : KrMean R x Φ) (ha : a ∈ R) (hb : b ∈ R) :
    dist (Φ a x) (Φ b x)≤dist (a x) (b x) := by
  have ht := h.contract (show a-b ∈ R from R.sub_mem ha hb)
  obtain ⟨ι,_,v,_,_,rfl⟩ := h.repr
  rw [krAverage_sub,sub_apply,sub_apply] at ht
  rwa [dist_eq_norm,dist_eq_norm]

theorem KrMean.comp (h : KrMean R x Φ) (k : KrMean R x Ψ) : KrMean R x (Φ ∘ Ψ) := by
  refine ⟨?_,fun a ha => (h.invariant _ (k.mem ha)).trans (k.invariant _ ha)⟩
  obtain ⟨ι,_,v,hv,hu,rfl⟩ := h.repr
  obtain ⟨κ,_,w,hw,ht,rfl⟩ := k.repr
  refine ⟨ι × κ,inferInstance,fun ij => w ij.2*v ij.1,
    fun ij => mul_mem (hw _) (hv _),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hu
    calc (∑ j, star (w j*v i)*(w j*v i)) =
        star (v i)*(∑ j, star (w j)*w j)*v i := by
          simp only [Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]
         _ = _ := by rw [ht,mul_one]
  · funext a
    simp only [Function.comp_apply,krAverage,Fintype.sum_prod_type,
      Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
variable {Φ Ψ : (H →L[ℂ] H) → H →L[ℂ] H}

theorem kr_scale {t : ℝ} (ht : 0≤t) (a b : H →L[ℂ] H) :
    star ((Real.sqrt t : ℂ) • a)*b*((Real.sqrt t : ℂ) • a)=t • (star a*b*a) := by
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt ht,Complex.coe_smul]

theorem KrMean.convex (h : KrMean R x Φ) (k : KrMean R x Ψ) {s t : ℝ}
    (hs : 0≤s) (ht : 0≤t) (he : s+t=1) :
    KrMean R x (fun a => s • Φ a+t • Ψ a) := by
  constructor
  · obtain ⟨ι,_,v,hv,hu,rfl⟩ := h.repr
    obtain ⟨κ,_,w,hw,hw',rfl⟩ := k.repr
    let u : ι ⊕ κ → H →L[ℂ] H :=
      Sum.elim (fun i => (Real.sqrt s : ℂ) • v i) (fun j => (Real.sqrt t : ℂ) • w j)
    have hm (i) : u i ∈ R := by
      cases i with
      | inl i => exact R.smul_mem (hv i) _
      | inr j => exact R.smul_mem (hw j) _
    have hf (a) : krAverage u a=s • krAverage v a+t • krAverage w a := by
      rw [krAverage,Fintype.sum_sum_type]
      simp only [u,Sum.elim_inl,Sum.elim_inr,kr_scale hs,kr_scale ht,krAverage,Finset.smul_sum]
    refine ⟨ι ⊕ κ,inferInstance,u,hm,?_,funext (fun a => (hf a).symm)⟩
    have h₁ := hf 1
    simp only [krAverage,mul_one,hu,hw',← add_smul,he,one_smul] at h₁
    exact h₁
  · intro a ha
    rw [add_apply,smul_apply,smul_apply,inner_add_right,
      ← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_smul_right,
      h.invariant a ha,k.invariant a ha,← add_mul,← Complex.ofReal_add,he,Complex.ofReal_one,one_mul]

def krOrbit (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) (a : H →L[ℂ] H) : Set H :=
  {y | ∃ Φ, KrMean R x Φ ∧ Φ a x=y}

theorem krOrbit_convex (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) (a : H →L[ℂ] H) :
    Convex ℝ (krOrbit R x a) := by
  rintro _ ⟨Φ,hΦ,rfl⟩ _ ⟨Ψ,hΨ,rfl⟩ s t hs ht he
  exact ⟨_,hΦ.convex hΨ hs ht he,rfl⟩

end PureSW
end
