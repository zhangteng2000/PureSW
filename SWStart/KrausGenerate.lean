import SWStart.KrausAverage

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
variable {ι : Type*} [Fintype ι]

theorem kr_rescale (w : ι → H →L[ℂ] H) :
    ∃ t : ℝ, 0<t ∧ ‖∑ i, star ((t:ℂ) • w i)*((t:ℂ) • w i)‖<1 := by
  let A := ∑ i, star (w i)*w i
  let t := (‖A‖+1)⁻¹
  have ht : 0<t := by unfold t;positivity
  have h₁ : t≤1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg A])
  have h₂ : t*‖A‖<1 := by
    unfold t
    rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    linarith
  have he : (∑ i,star ((t:ℂ) • w i)*((t:ℂ) • w i)) = ((t:ℂ)*(t:ℂ)) • A := by
    unfold A
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul]
  refine ⟨t,ht,?_⟩
  rw [he,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ht.le h₁) (norm_nonneg A)).trans_lt h₂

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
theorem kr_remainder {ι : Type*} [Fintype ι] (d : StandardModular R x)
    (v : ι → H →L[ℂ] H) (hv : ∀ i, v i ∈ R) (hn : ‖∑ i, star (v i)*v i‖<1) :
    ∃ T ∈ R, IsUnit T ∧ star T*T=1-∑ i, star (v i)*v i := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let A := ∑ i, star (v i)*v i
  have ha : A ∈ R := R.sum_mem (fun i _ => R.mul_mem (show star (v i) ∈ R from star_mem (hv i)) (hv i))
  have hp : 0≤A := Finset.sum_nonneg (fun i _ => star_mul_self_nonneg (v i))
  have hd : 0≤1-A := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg A hp).mp hn.le)
  let T := CFC.sqrt (1-A)
  have he : T*T=1-A := CFC.sqrt_mul_sqrt_self _ hd
  have hs : star T=T := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hm : T ∈ R := by
    apply kr_mem_of_commute d
    intro b hb
    have hh := (commutant_iff.mp hb _ (R.sub_mem R.one_mem ha)).symm
    exact hh.cfcₙ_nnreal NNReal.sqrt
  have hu : IsUnit T := by
    apply (isUnit_pow_iff (by decide : (2:ℕ)≠0)).mp
    rw [sq,he]
    exact isUnit_one_sub_of_norm_lt_one hn
  exact ⟨T,hm,hu,by rw [hs,he]⟩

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
universe u
variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G} {ι : Type*} [Fintype ι]

theorem kraus_complete
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      AzRecovery K)
    (d : StandardModular B z) (w : ι → G →L[ℂ] G)
    (hw : ∀ i, w i ∈ B) {τ : ι → ι} (hp : ∀ i, d.j.J (w i z)=w (τ i) z) :
    ∃ t : ℝ, 0<t ∧ ∃ v : Option ι → G →L[ℂ] G,
      (∀ i, v (some i)=(t:ℂ) • w i) ∧ (∀ i, v i ∈ B) ∧
      (∑ i, star (v i)*v i)=1 ∧ ∀ i, d.j.J (v i z)=v (Option.map τ i) z := by
  obtain ⟨t,ht,h₁⟩ := kr_rescale w
  let f (i : ι) := (t:ℂ) • w i
  have hf (i) : f i ∈ B := B.smul_mem (hw i) _
  obtain ⟨T,hT,hunit,he⟩ := kr_remainder d f hf h₁
  obtain ⟨r,hr,he',hj⟩ := kraus_modular_root h d T hT hunit
  let v : Option ι → G →L[ℂ] G := fun i => Option.casesOn i r f
  refine ⟨t,ht,v,fun _ => rfl,?_,?_,?_⟩
  · rintro (_|i)
    · exact hr
    · exact hf i
  · rw [Fintype.sum_option]
    change star r*r+(∑ i, star (f i)*f i)=1
    rw [he',he,sub_add_cancel]
  · rintro (_|i)
    · exact hj
    · change d.j.J ((t:ℂ) • w i z)=(t:ℂ) • w (τ i) z
      rw [d.j.conj,Complex.star_def,Complex.conj_ofReal,hp]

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
universe u
variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G} {ι : Type*} [Fintype ι]

/-- A finite generating set with paired elements can be included in one state-preserving column. -/
theorem kraus_generate
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      AzRecovery K)
    (d : StandardModular B z) (b : ι → G →L[ℂ] G)
    (hb : ∀ i, b i ∈ B) (hc : ∀ i, ∃ c ∈ B, d.j.J (b i z)=c z) :
    ∃ t : ℝ, 0<t ∧ ∃ v : Option (ι × Bool) → G →L[ℂ] G,
      (∀ i, v (some (i,false))=(t:ℂ) • b i) ∧ (∀ i, v i ∈ B) ∧
      (∑ i, star (v i)*v i)=1 ∧
      ∃ τ : Option (ι × Bool) → Option (ι × Bool), Function.Involutive τ ∧
        ∀ i, d.j.J (v i z)=v (τ i) z := by
  choose c hm he using hc
  let w (p : ι × Bool) := if p.2 then c p.1 else b p.1
  let f (p : ι × Bool) := (p.1,!p.2)
  have hw (p) : w p ∈ B := by
    rcases p with ⟨i,_|_⟩
    · exact hb i
    · exact hm i
  have hp (p) : d.j.J (w p z)=w (f p) z := by
    rcases p with ⟨i,_|_⟩
    · exact he i
    · change d.j.J (c i z)=b i z
      rw [← he,d.j.invol]
  obtain ⟨t,ht,v,hv,hB,hu,hJ⟩ := kraus_complete h d w hw hp
  refine ⟨t,ht,v,fun i => hv (i,false),hB,hu,Option.map f,?_,hJ⟩
  rintro (_|⟨i,_|_⟩) <;> rfl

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
universe u
variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G} {ι : Type*} [Fintype ι]

theorem kraus_average_for
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      AzRecovery K)
    (d : StandardModular B z) (b : ι → G →L[ℂ] G)
    (hb : ∀ i, b i ∈ B) (hc : ∀ i, ∃ c ∈ B, d.j.J (b i z)=c z) :
    ∃ v : Option (ι × Bool) → G →L[ℂ] G,
      (∀ i, v i ∈ B) ∧ (∑ i, star (v i)*v i)=1 ∧
      (∀ a ∈ B, ⟪z,krAverage v a z⟫_ℂ=⟪z,a z⟫_ℂ) ∧
      (∀ a ∈ B, krAverage v a=a → ∀ i, Commute a (b i)) := by
  obtain ⟨t,ht,v,he,hv,hu,τ,hτ,hp⟩ := kraus_generate h d b hb hc
  have hi (a) (ha : a ∈ B) : ⟪z,krAverage v a z⟫_ℂ=⟪z,a z⟫_ℂ :=
    kr_average_invariant d hv hu hτ hp ha
  refine ⟨v,hv,hu,hi,?_⟩
  intro a ha hf i
  have hk := (krAverage_fixed_commute d hv hu hi ha hf (some (i,false))).symm.eq
  rw [he,mul_smul_comm,smul_mul_assoc] at hk
  have hh : (t:ℂ) • (a*b i-b i*a)=0 := by rw [smul_sub,hk,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by exact_mod_cast ht.ne'))

end PureSW
end
