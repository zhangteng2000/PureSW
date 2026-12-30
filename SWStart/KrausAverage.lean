import SWStart.KrausRoot

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
variable {ι : Type*} [Fintype ι] {v : ι → H →L[ℂ] H} {τ : ι → ι}

def krAverage (w : ι → H →L[ℂ] H) (a : H →L[ℂ] H) :=
  ∑ i, star (w i)*a*w i

theorem kr_sum_inner (hu : (∑ i,star (v i)*v i)=1) (z w : H) :
    (∑ i, ⟪v i z,v i w⟫_ℂ)=⟪z,w⟫_ℂ := by
  have he := DFunLike.congr_fun hu w
  rw [ContinuousLinearMap.sum_apply,one_apply_eq_self] at he
  simp only [adj_pair,← mul_apply_eq_comp,← inner_sum,he]

theorem kr_average_invariant (d : StandardModular R x)
    (hv : ∀ i, v i ∈ R) (hu : (∑ i,star (v i)*v i)=1)
    (ht : Function.Involutive τ) (hp : ∀ i, d.j.J (v i x)=v (τ i) x)
    (ha : a ∈ R) : ⟪x,krAverage v a x⟫_ℂ=⟪x,a x⟫_ℂ := by
  let b := d.j.mirror a
  have hm : b ∈ commutantAlgebra R := d.mirror_left a ha
  have he (i) : ⟪x,(star (v i)*a*v i) x⟫_ℂ=⟪v (τ i) (b x),v (τ i) x⟫_ℂ := by
    have hh : d.j.J (a (v i x))=v (τ i) (b x) := by
      calc d.j.J (a (v i x)) = b (d.j.J (v i x)) := by rw [show b=d.j.mirror a from rfl,d.j.apply,d.j.invol]
           _ = _ := by rw [hp,← mul_apply_eq_comp,(commutant_iff.mp hm _ (hv _)).eq,mul_apply_eq_comp]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair,← hh,← hp,
      d.j.swap,d.j.invol]
  rw [krAverage,ContinuousLinearMap.sum_apply,inner_sum]
  calc _ = ∑ i, ⟪v i (b x),v i x⟫_ℂ := Fintype.sum_bijective τ ht.bijective _ _ he
       _ = _ := by rw [kr_sum_inner hu,show b=d.j.mirror a from rfl,d.j.apply,d.fixed,d.j.swap,d.fixed]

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
variable {ι : Type*} [Fintype ι] {v : ι → H →L[ℂ] H} {τ : ι → ι}

theorem kr_pair_prod (d : StandardModular R x)
    {p q : H →L[ℂ] H} (ha : a ∈ R) (hq : q ∈ R)
    (he : d.j.J (a x)=b x) (he' : d.j.J (p x)=q x) :
    d.j.J ((a*p) x)=(q*b) x := by
  have hc := commutant_iff.mp (d.mirror_left a ha) q hq
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← he]
  calc d.j.J (a (p x)) = d.j.mirror a (d.j.J (p x)) := by rw [d.j.apply,d.j.invol]
       _ = _ := by rw [he',← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,d.j.apply,d.fixed]

theorem krAverage_pair (v : ι → H →L[ℂ] H) (a : H →L[ℂ] H) (u w : H) :
    ⟪u,krAverage v a w⟫_ℂ=∑ i, ⟪v i u,a (v i w)⟫_ℂ := by
  rw [krAverage,sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,adj_pair]

theorem krAverage_energy (hu : (∑ i,star (v i)*v i)=1)
    (h : ⟪x,krAverage v (star a*a) x⟫_ℂ=⟪x,(star a*a) x⟫_ℂ) :
    (∑ i, ‖(v i*a-a*v i) x‖^2)=
      2*‖a x‖^2-2*(⟪a x,krAverage v a x⟫_ℂ).re := by
  have hsq (z : H) : (⟪z,z⟫_ℂ).re=‖z‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  have hre (z : ℂ) : RCLike.re z=z.re := rfl
  have h₁ : (∑ i, ‖v i (a x)‖^2)=‖a x‖^2 := by
    have he := congrArg Complex.re (kr_sum_inner hu (a x) (a x))
    simpa only [Complex.re_sum,hsq] using he
  have h₂ : (∑ i, ‖a (v i x)‖^2)=‖a x‖^2 := by
    rw [krAverage_pair] at h
    simp only [mul_apply_eq_comp,← adj_pair] at h
    simpa only [Complex.re_sum,hsq] using congrArg Complex.re h
  simp only [sub_apply,mul_apply_eq_comp,norm_sub_sq (𝕜 := ℂ),hre]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h₁,h₂,krAverage_pair,Complex.re_sum,
    Finset.mul_sum]
  ring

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
theorem krAverage_fixed_commute {ι : Type*} [Fintype ι]
    (d : StandardModular R x) {v : ι → H →L[ℂ] H}
    (hv : ∀ i, v i ∈ R) (hu : (∑ i,star (v i)*v i)=1)
    (h : ∀ b ∈ R, ⟪x,krAverage v b x⟫_ℂ=⟪x,b x⟫_ℂ)
    (ha : a ∈ R) (hf : krAverage v a=a) (i : ι) : Commute (v i) a := by
  have ht := krAverage_energy hu (h _ (mul_mem (star_mem ha) ha))
  have he : (⟪a x,a x⟫_ℂ).re=‖a x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hf,he,sub_self] at ht
  have hzero : (v i*a-a*v i) x=0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
      ‖(v j*a-a*v j) x‖)).mp ht i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  let p := v i*a-a*v i
  have hp : p ∈ R := R.sub_mem (R.mul_mem (hv i) ha) (R.mul_mem ha (hv i))
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.ext
  intro z
  apply DenseRange.induction_on d.codense (p := fun w => p w=0) z
    (isClosed_eq p.continuous continuous_const)
  intro b
  change p (b.val x)=0
  rw [← mul_apply_eq_comp,(commutant_iff.mp b.property _ hp).eq.symm,mul_apply_eq_comp]
  exact (congrArg b.val hzero).trans (map_zero _)

end PureSW
end
