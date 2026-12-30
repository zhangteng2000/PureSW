import SWStart.KrausMeans

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
theorem krOrbit_realize (d : StandardModular R x) (ha : a ∈ R)
    {z : H} (hz : z ∈ closure (krOrbit R x a)) :
    ∃ b ∈ R, b x=z := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hz
  choose Φ hΦ he using (show ∀ n, ∃ Φ, KrMean R x Φ ∧ Φ a x=u n from hu)
  obtain ⟨f,_,hf⟩ := weak_limit_maps Φ (fun n => (hΦ n).bound)
    (fun n => (hΦ n).add) (fun n => (hΦ n).smul)
  have hmem (n) : Φ n a ∈ commutantAlgebra (commutantAlgebra R) :=
    commutant_iff.mpr (fun c hc => (commutant_iff.mp hc _ ((hΦ n).mem ha)).symm)
  have hfm : f a ∈ commutantAlgebra (commutantAlgebra R) :=
    wot_centralizer hmem (hf a)
  refine ⟨f a,kr_mem_of_commute d (commutant_iff.mp hfm),?_⟩
  apply ext_inner_left ℂ
  intro w
  have ht : Tendsto (fun n => ⟪w,u n⟫_ℂ) alongNat (𝓝 ⟪w,z⟫_ℂ) := (tendsto_const_nhds (x := w)).inner
    (hl.mono_left (show alongNat ≤ atTop from Ultrafilter.of_le _))
  apply tendsto_nhds_unique_of_eventuallyEq (hf a w x) ht
  exact Eventually.of_forall fun n => by dsimp;rw [he]

theorem krOrbit_stable (ha : a ∈ R) (hb : b ∈ R) (hz : b x ∈ closure (krOrbit R x a))
    {Φ : (H →L[ℂ] H) → H →L[ℂ] H} (h : KrMean R x Φ) :
    Φ b x ∈ closure (krOrbit R x a) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨Ψ,hΨ,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact ⟨_,⟨_,h.comp hΨ,rfl⟩,(h.dist hb (hΨ.mem ha)).trans_lt he⟩

theorem krOrbit_ext (d : StandardModular R x) (ha : a ∈ R) (hb : b ∈ R)
    (he : a x=b x) : a=b := by
  apply ContinuousLinearMap.ext
  intro z
  apply DenseRange.induction_on d.codense (p := fun w => a w=b w) z
    (isClosed_eq a.continuous b.continuous)
  intro c
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp b,(commutant_iff.mp c.property _ hb).eq.symm,
    (commutant_iff.mp c.property _ ha).eq.symm,mul_apply_eq_comp,mul_apply_eq_comp,he]

theorem krOrbit_fixed (d : StandardModular R x) (ha : a ∈ R) :
    ∃ b ∈ R, b x ∈ closure (krOrbit R x a) ∧
      ∀ Φ, KrMean R x Φ → Φ b=b := by
  have hn : (krOrbit R x a).Nonempty := ⟨a x,id,kr_identity R x,rfl⟩
  have hc := (krOrbit_convex R x a).closure
  obtain ⟨z,hz,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn.closure
    isClosed_closure.isComplete hc (0:H)
  obtain ⟨b,hb,rfl⟩ := krOrbit_realize d ha hz
  refine ⟨b,hb,hz,?_⟩
  intro Φ hΦ
  have hv := (norm_eq_iInf_iff_real_inner_le_zero hc hz).mp hm _
    (krOrbit_stable ha hb hz hΦ)
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hv
  have he := pow_le_pow_left₀ (norm_nonneg _) (hΦ.contract hb) 2
  apply krOrbit_ext d (hΦ.mem hb) hb
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have ht := norm_sub_sq_real (Φ b x) (b x)
  rw [real_inner_comm] at ht
  nlinarith [norm_nonneg (Φ b x-b x)]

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
/-- The closure of the orbit under the center. -/
def krCenterSpace (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H :=
  (krRange (R ⊓ commutantAlgebra R) x).topologicalClosure

instance krCenterComplete (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    CompleteSpace (krCenterSpace R x) :=
  (krRange (R ⊓ commutantAlgebra R) x).isClosed_topologicalClosure.completeSpace_coe

def krCenterProj (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : H →L[ℂ] H :=
  (krCenterSpace R x).starProjection

variable {Φ : (H →L[ℂ] H) → H →L[ℂ] H}

theorem KrMean.left (h : KrMean R x Φ) (hb : b ∈ commutantAlgebra R)
    (a : H →L[ℂ] H) : Φ (b*a)=b*Φ a := by
  obtain ⟨ι,_,v,hv,_,rfl⟩ := h.repr
  rw [krAverage,krAverage,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc := (commutant_iff.mp hb (star (v i)) (star_mem (hv i))).eq
  rw [← mul_assoc,← mul_assoc,← mul_assoc,hc]

theorem KrMean.one (h : KrMean R x Φ) : Φ 1=1 := by
  obtain ⟨ι,_,v,_,hu,rfl⟩ := h.repr
  simpa only [krAverage,mul_one] using hu

theorem KrMean.center (h : KrMean R x Φ) (hb : b ∈ commutantAlgebra R) : Φ b=b := by
  have he := h.left hb 1
  rwa [mul_one,h.one,mul_one] at he

theorem KrMean.center_pair (h : KrMean R x Φ) (ha : a ∈ R)
    (hb : b ∈ R ⊓ commutantAlgebra R) : ⟪Φ a x,b x⟫_ℂ=⟪a x,b x⟫_ℂ := by
  have h₁ : star b ∈ R := star_mem hb.1
  have h₂ : star b ∈ commutantAlgebra R := star_mem hb.2
  have he := h.invariant (star b*a) (mul_mem h₁ ha)
  rw [h.left h₂,mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair,← adj_pair] at he
  rw [← inner_conj_symm,← inner_conj_symm (a x),he]

theorem KrMean.project (h : KrMean R x Φ) (ha : a ∈ R) :
    krCenterProj R x (Φ a x)=krCenterProj R x (a x) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem (krCenterSpace R x))
  intro w hw
  rw [sub_zero]
  refine closure_minimal (s := (krRange (R ⊓ commutantAlgebra R) x : Set H))
    (t := {u | ⟪Φ a x-a x,u⟫_ℂ=0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hw
  rintro _ ⟨c,rfl⟩
  change ⟪Φ a x-a x,c.val x⟫_ℂ=0
  rw [inner_sub_left,h.center_pair ha c.property,sub_self]

theorem krMean_center_contract (h : KrMean R x Φ) (ha : a ∈ R)
    {z : H} (hz : z ∈ krCenterSpace R x) :
    dist (Φ a x) z ≤ dist (a x) z := by
  refine closure_minimal (s := (krRange (R ⊓ commutantAlgebra R) x : Set H))
    (t := {u | dist (Φ a x) u ≤ dist (a x) u}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) hz
  rintro _ ⟨b,rfl⟩
  have he := h.dist ha (show b.val ∈ R from b.property.1)
  rw [h.center b.property.2] at he
  exact he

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
variable {Φ : (H →L[ℂ] H) → H →L[ℂ] H}

theorem KrMean.fin (h : KrMean R x Φ) :
    ∃ (n : ℕ) (v : Fin n → H →L[ℂ] H), (∀ i, v i ∈ R) ∧
      (∑ i,star (v i)*v i)=1 ∧ Φ=krAverage v := by
  classical
  obtain ⟨ι,_,w,hw,hu,rfl⟩ := h.repr
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,fun i => w (e i),fun i => hw _,?_,?_⟩
  · exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hu
  · funext a
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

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
  {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G}
  (h : ∀ (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L],
    AzRecovery L)
  (d : StandardModular B z)
  (hd : ∀ a ∈ B, (∀ b ∈ B, ∀ c ∈ B, d.j.J (b z)=c z → Commute a b) →
    ∀ b ∈ B, Commute a b)
include h d hd

theorem krOrbit_center {T : G →L[ℂ] G} (hT : T ∈ B) :
    krCenterProj B z (T z) ∈ closure (krOrbit B z T) := by
  obtain ⟨A,hA,h₀,hfix⟩ := krOrbit_fixed d hT
  have hc : A ∈ commutantAlgebra B := by
    apply commutant_iff.mpr
    apply hd A hA
    intro b hb c hc he
    obtain ⟨v,hv,hu,hi,hb'⟩ := kraus_average_for h d (fun _ : Unit => b)
      (fun _ => hb) (fun _ => ⟨c,hc,he⟩)
    have hm : KrMean B z (krAverage v) := ⟨⟨_,inferInstance,v,hv,hu,rfl⟩,hi⟩
    exact hb' A hA (hfix _ hm) ()
  have h₁ : A z ∈ krCenterSpace B z :=
    (krRange (B ⊓ commutantAlgebra B) z).le_topologicalClosure ⟨⟨A,hA,hc⟩,rfl⟩
  have h₂ : krCenterProj B z (A z)=A z :=
    Submodule.starProjection_eq_self_iff.mpr h₁
  have h₃ : krCenterProj B z (A z)=krCenterProj B z (T z) := by
    refine closure_minimal (s := krOrbit B z T)
      (t := {u | krCenterProj B z u=krCenterProj B z (T z)})
      ?_ (isClosed_eq (krCenterProj B z).continuous continuous_const) h₀
    rintro _ ⟨Φ,hΦ,rfl⟩
    exact hΦ.project hT
  rwa [← h₃,h₂]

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
  {B : StarSubalgebra ℂ (G →L[ℂ] G)} {z : G}
  (h : ∀ (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L],
    AzRecovery L)
  (d : StandardModular B z)
  (hd : ∀ a ∈ B, (∀ b ∈ B, ∀ c ∈ B, d.j.J (b z)=c z → Commute a b) →
    ∀ b ∈ B, Commute a b)
include h d hd

theorem krOrbit_finite {ι : Type*} (T : ι → G →L[ℂ] G) (hT : ∀ i, T i ∈ B)
    (s : Finset ι) {ε : ℝ} (hε : 0<ε) :
    ∃ Φ, KrMean B z Φ ∧ ∀ i ∈ s, dist (Φ (T i) z) (krCenterProj B z (T i z))<ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,kr_identity B z,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Φ,hΦ,he⟩ := ih
    have ha := hΦ.mem (hT i)
    have hh := krOrbit_center h d hd ha
    rw [hΦ.project (hT i)] at hh
    obtain ⟨_,⟨Ψ,hΨ,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp hh ε hε
    refine ⟨_,hΨ.comp hΦ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rwa [dist_comm] at hi
    · exact (krMean_center_contract hΨ (hΦ.mem (hT j))
        ((krCenterSpace B z).starProjection_apply_mem (T j z))).trans_lt (he j hj)

theorem kraus_finite_mean {ι : Type*} [Fintype ι]
    (T : ι → G →L[ℂ] G) (hT : ∀ i, T i ∈ B) {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (v : Fin n → G →L[ℂ] G), (∀ i, v i ∈ B) ∧
      (∑ i,star (v i)*v i)=1 ∧
      (∀ a ∈ B, ⟪z,krAverage v a z⟫_ℂ=⟪z,a z⟫_ℂ) ∧
      ∀ i, dist (krAverage v (T i) z) (krCenterProj B z (T i z))<ε := by
  obtain ⟨Φ,hΦ,he⟩ := krOrbit_finite h d hd T hT Finset.univ hε
  obtain ⟨n,v,hv,hu,rfl⟩ := hΦ.fin
  exact ⟨n,v,hv,hu,hΦ.invariant,fun i => he i (Finset.mem_univ _)⟩

end PureSW
end
