import SWStart.KrausOrbit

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

def krAct (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : R →ₗ[ℂ] H where
  toFun a := a.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kr_dual_element (d : StandardModular R x)
    (h : ∀ a ∈ R, ⟪x,krAverage v a x⟫_ℂ=⟪x,a x⟫_ℂ) (i : ι) :
    ∃ b ∈ R, d.j.J (v i x)=b x := by
  let e := krAct R x
  let f := krAct R (v i x)
  have hd : DenseRange e := d.dense
  have hb : ∃ C : ℝ, ∀ a : R, ‖f a‖ ≤ C*‖e a‖ := by
    refine ⟨1,fun a => ?_⟩
    rw [one_mul]
    have he := h (star a.val*a.val) (mul_mem (star_mem a.property) a.property)
    rw [krAverage_pair] at he
    simp only [mul_apply_eq_comp,← adj_pair] at he
    have hs (w : H) : (⟪w,w⟫_ℂ).re=‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have ht := congrArg Complex.re he
    simp only [Complex.re_sum,hs] at ht
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖a.val (v i x)‖^2 ≤ ‖a.val x‖^2
    rw [← ht]
    exact Finset.single_le_sum (f := fun j => ‖a.val (v j x)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let L := f.extendOfNorm e
  have he (a : R) : L (a.val x)=a.val (v i x) := LinearMap.extendOfNorm_eq hd hb a
  have hm : L ∈ commutantAlgebra R := by
    apply commutant_iff.mpr
    intro a ha
    apply ContinuousLinearMap.ext
    intro z
    apply DenseRange.induction_on d.dense (p := fun w => (L*a) w=(a*L) w) z
      (isClosed_eq (L*a).continuous (a*L).continuous)
    intro b
    rw [mul_apply_eq_comp,mul_apply_eq_comp,he b,← mul_apply_eq_comp a b.val]
    exact he ⟨a*b.val,mul_mem ha b.property⟩
  have hL : L x=v i x := by
    have h' : L ((1 : H →L[ℂ] H) x)=(1 : H →L[ℂ] H) (v i x) := he ⟨1,R.one_mem⟩
    rwa [one_apply_eq_self,one_apply_eq_self] at h'
  exact ⟨d.j.mirror L,d.mirror_right _ hm,
    by rw [d.j.apply,d.fixed,hL]⟩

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
variable {ι : Type*} [Fintype ι] {v w : ι → H →L[ℂ] H}

theorem kr_dual_coeff (d : StandardModular R x)
    (hp : ∀ i, d.j.J (v i x)=w i x) (b : H →L[ℂ] H) :
    ⟪x,krAverage w b x⟫_ℂ=∑ i, ⟪d.j.mirror b (v i x),v i x⟫_ℂ := by
  rw [krAverage_pair]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [d.j.apply,hp,d.j.swap,hp]

theorem kr_dual_invariant (d : StandardModular R x)
    (hv : ∀ i, v i ∈ R) (hu : (∑ i,star (v i)*v i)=1)
    (hp : ∀ i, d.j.J (v i x)=w i x) (ha : a ∈ R) :
    ⟪x,krAverage w a x⟫_ℂ=⟪x,a x⟫_ℂ := by
  rw [kr_dual_coeff d hp]
  have he (i) : d.j.mirror a (v i x)=v i (d.j.mirror a x) := by
    exact DFunLike.congr_fun (commutant_iff.mp (d.mirror_left a ha) _ (hv i)).eq x
  simp only [he,kr_sum_inner hu,d.j.apply,d.fixed]
  rw [d.j.swap,d.fixed]

theorem kr_dual_unital (d : StandardModular R x)
    (h : ∀ a ∈ R, ⟪x,krAverage v a x⟫_ℂ=⟪x,a x⟫_ℂ)
    (hw : ∀ i, w i ∈ R) (hp : ∀ i, d.j.J (v i x)=w i x) :
    (∑ i, star (w i)*w i)=1 := by
  let S := ∑ i, star (w i)*w i
  have hs : S ∈ R := R.sum_mem (fun i _ => R.mul_mem
    (show star (w i) ∈ R from star_mem (hw i)) (hw i))
  have he (b : H →L[ℂ] H) (hb : b ∈ commutantAlgebra R) :
      ⟪x,krAverage w b x⟫_ℂ=⟪x,b x⟫_ℂ := by
    have hh := h _ (d.mirror_right b hb)
    rw [krAverage_pair] at hh
    have hk := congrArg (starRingEnd ℂ) hh
    simp only [map_sum,inner_conj_symm] at hk
    rw [kr_dual_coeff d hp,hk,d.j.apply,d.fixed,d.j.swap,d.fixed]
  apply krOrbit_ext d hs R.one_mem
  rw [one_apply_eq_self]
  apply ext_inner_left ℂ
  intro z
  apply DenseRange.induction_on d.codense (p := fun u => ⟪u,S x⟫_ℂ=⟪u,x⟫_ℂ)
    z (isClosed_eq (by fun_prop) (by fun_prop))
  intro b
  have hb : star b.val ∈ commutantAlgebra R := star_mem b.property
  have hk : star b.val*S=krAverage w (star b.val) := by
    rw [show S=_ from rfl,Finset.mul_sum,krAverage]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc,(commutant_iff.mp hb _ (star_mem (hw i))).eq]
  rw [adj_pair,adj_pair,← mul_apply_eq_comp,hk,he _ hb]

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
theorem kr_mean_pair (d : StandardModular R x) {Φ : (H →L[ℂ] H) → H →L[ℂ] H}
    (h : KrMean R x Φ) :
    ∃ (n : ℕ) (u : Fin n × Fin n → H →L[ℂ] H), (∀ i, u i ∈ R) ∧
      (∑ i,star (u i)*u i)=1 ∧ (∀ i, d.j.J (u i x)=u i.swap x) ∧
      (∀ a ∈ R, ⟪x,krAverage u a x⟫_ℂ=⟪x,a x⟫_ℂ) ∧
      ∀ a ∈ R, ∀ z ∈ krCenterSpace R x, dist (krAverage u a x) z≤dist (Φ a x) z := by
  obtain ⟨n,v,hv,hu,rfl⟩ := h.fin
  choose w hw hp using kr_dual_element d h.invariant
  have h₁ := kr_dual_unital d h.invariant hw hp
  have h₂ : KrMean R x (krAverage w) :=
    ⟨⟨_,inferInstance,w,hw,h₁,rfl⟩,fun _ ha => kr_dual_invariant d hv hu hp ha⟩
  let u (ij : Fin n × Fin n) := v ij.2*w ij.1
  have he (a) : krAverage u a=krAverage w (krAverage v a) := by
    simp only [u,krAverage,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,
      star_mul,mul_assoc]
  have h₃ := h₂.comp h
  have ht : KrMean R x (krAverage u) := by
    have hh : krAverage u=krAverage w ∘ krAverage v := funext he
    rwa [hh]
  refine ⟨n,u,fun i => mul_mem (hv _) (hw _),?_,?_,ht.invariant,?_⟩
  · simpa only [krAverage,mul_one] using ht.one
  · rintro ⟨i,j⟩
    have he' : d.j.J (w i x)=v i x := by rw [← hp,d.j.invol]
    exact kr_pair_prod d (hv j) (hv i) (hp j) he'
  · intro a ha z hz
    rw [he]
    exact krMean_center_contract h₂ (h.mem ha) hz

end PureSW
end
