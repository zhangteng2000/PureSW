import SWStart.SupportedTrace

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

namespace RealSpace

scoped instance realInnerOfComplex : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal ℂ H

end RealSpace

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {S : Set (H →L[ℂ] H)} {x y : H} {a b : H →L[ℂ] H}

open scoped RealSpace

def saVectors (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℝ H where
  carrier := {v | ∃ a ∈ R, star a = a ∧ v = a x}
  zero_mem' := ⟨0,R.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,hs,rfl⟩ ⟨b,hb,ht,rfl⟩
    exact ⟨a+b,R.add_mem ha hb,by rw [star_add,hs,ht],rfl⟩
  smul_mem' := by
    rintro r _ ⟨a,ha,hs,rfl⟩
    refine ⟨r • a,?_,?_,rfl⟩
    · rw [← Complex.coe_smul]
      exact R.smul_mem ha _
    · rw [star_smul,star_trivial,hs]

def saBallAt (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Set H :=
  {v | ∃ a ∈ R, star a = a ∧ ‖a‖ ≤ 1 ∧ v = a x}

theorem saBallAt_closed (S : Set (H →L[ℂ] H)) (x : H) :
    IsClosed (saBallAt (StarSubalgebra.centralizer ℂ S) x) := by
  apply isClosed_of_closure_subset
  intro z hz
  apply realImage_exact
  intro t ht
  obtain ⟨_,⟨a,ha,hs,hn,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hz _ ht
  exact ⟨a,ha,hs,hn,he⟩

theorem saBallAt_convex (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    Convex ℝ (saBallAt R x) := by
  rintro _ ⟨a,ha,hs,hn,rfl⟩ _ ⟨b,hb,ht,hm,rfl⟩ r s hr he hr'
  refine ⟨r • a+s • b,?_,?_,?_,rfl⟩
  · rw [← Complex.coe_smul,← Complex.coe_smul s]
    exact R.add_mem (R.smul_mem ha _) (R.smul_mem hb _)
  · rw [star_add,star_smul,star_smul,star_trivial r,star_trivial s,hs,ht]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg he]
    exact (add_le_add (mul_le_of_le_one_right hr hn) (mul_le_of_le_one_right he hm)).trans_eq hr'

theorem saBallAt_sub (h : y ∈ saBallAt R x) : y ∈ saVectors R x := by
  obtain ⟨a,ha,hs,_,h⟩ := h
  exact ⟨a,ha,hs,h⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {S : Set (H →L[ℂ] H)} {x y : H} {a b : H →L[ℂ] H}

open scoped RealSpace

/-- The supporting functional inequality needed for real orthogonal projection. -/
theorem weighted_support (c : ℂ) (hc' : c.re = 1) (x : H) (ha : a ∈ StarSubalgebra.centralizer ℂ S)
    (hs : IsSelfAdjoint a) (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hn : ‖b‖ ≤ 1) :
    ∃ U ∈ StarSubalgebra.centralizer ℂ S, star U = U ∧ ‖U‖ ≤ 1 ∧
      ⟪a x,b x⟫_ℝ ≤ ⟪a x,c • U x⟫_ℝ := by
  let R := StarSubalgebra.centralizer ℂ S
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨p,hp,hi,hpos,hneg,hc⟩ := support_for_sign a
  let U := p+p-1
  have haU : star U = U := by simp only [U,star_sub,star_add,star_one,hp]
  have hu : U*U = 1 := by
    simp only [U,sub_mul,add_mul,mul_sub,mul_add,mul_one,one_mul,hi]
    abel
  have hU : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [haU,hu],by rw [haU,hu]⟩
  have he : U * a = a⁺ + a⁻ := by
    calc
      U*a = U * (a⁺ - a⁻) := by rw [CFC.posPart_sub_negPart a hs]
      _ = a⁺ + a⁻ := by
        simp only [U,sub_mul,add_mul,mul_sub,one_mul,hpos,hneg]
        abel
  have hps : 0 ≤ U*a := he.symm ▸ add_nonneg (CFC.posPart_nonneg a) (CFC.negPart_nonneg a)

  have hpR : p ∈ R := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro c hc'
    obtain ⟨h,h'⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).mp ha _ hc'
    exact ⟨(hc _ h.symm h'.symm).symm,(hc _ h'.symm (by rw [star_star]; exact h.symm)).symm⟩
  have hUR : U ∈ R := R.sub_mem (R.add_mem hpR hpR) R.one_mem
  have hUC : Commute U a :=
    ((hc a (.refl _) (by rw [hs.star_eq])).add_left
      (hc a (.refl _) (by rw [hs.star_eq]))).sub_left (.one_left _)
  let T := CFC.sqrt (U*a)
  have hT : star T = T := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hT₂ : T*T = U*a := CFC.sqrt_mul_sqrt_self _ hps
  have hTU : Commute T U := ((Commute.refl U).mul_left hUC.symm).cfcₙ_nnreal NNReal.sqrt
  have hTb : Commute T b :=
    (commutant_iff.mp hb _ (R.mul_mem hUR ha)).symm.cfcₙ_nnreal NNReal.sqrt
  have h₁ : a = T*(U*T) := by rw [← mul_assoc,hTU.eq,mul_assoc,hT₂,← mul_assoc,hu,one_mul]
  have hx (v : H →L[ℂ] H) (hv : Commute T v) :
      ⟪a x,v x⟫_ℝ = ⟪U (T x),v (T x)⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,h₁,mul_apply_eq_comp,
      mul_apply_eq_comp,adj_pair,hT,← mul_apply_eq_comp T,hv.eq,mul_apply_eq_comp]
  refine ⟨U,hUR,haU,U.opNorm_le_bound zero_le_one
    (fun w => by rw [unitary_preserves_norm hU,one_mul]),?_⟩
  have hm : ⟪a x,U x⟫_ℂ = ⟪U (T x),U (T x)⟫_ℂ := by
    rw [h₁,mul_apply_eq_comp,mul_apply_eq_comp,adj_pair,hT,← mul_apply_eq_comp T,hTU.eq,
      mul_apply_eq_comp]
  have hμ : ⟪a x,c • U x⟫_ℝ = ⟪a x,U x⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_right,hm,
      inner_self_eq_norm_sq_to_K]
    change (c * (↑‖U (T x)‖ : ℂ)^2).re = ((↑‖U (T x)‖ : ℂ)^2).re
    simp [← Complex.ofReal_pow,hc']
  rw [hμ,hx b hTb,hx U hTU,real_inner_self_eq_norm_sq,unitary_preserves_norm hU]
  apply (real_inner_le_norm _ _).trans
  rw [unitary_preserves_norm hU,pow_two]
  exact mul_le_mul_of_nonneg_left
    ((b.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {S : Set (H →L[ℂ] H)} {x y : H} {a b : H →L[ℂ] H}

open scoped RealSpace

/-- Compression of complex scalar multiplication to a closed real subspace. -/
def realCompress (K : Submodule ℝ H) [K.HasOrthogonalProjection] (c : ℂ) : H →ₗ[ℝ] H where
  toFun v := K.starProjection (c • v)
  map_add' _ _ := by rw [smul_add,map_add]
  map_smul' r v := by rw [smul_comm c r,map_smul]; rfl

omit [CompleteSpace H] in
theorem inner_project_real {K : Submodule ℝ H} [K.HasOrthogonalProjection] (hx : x ∈ K)
    (y : H) : ⟪x,K.starProjection y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have h := (Submodule.mem_orthogonal K _).mp
    (Submodule.sub_starProjection_mem_orthogonal y) x hx
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

omit [CompleteSpace H] in
theorem compress_lower {K : Submodule ℝ H} [K.HasOrthogonalProjection] {c : ℂ}
    (hc : c.re = 1) (hx : x ∈ K) : ‖x‖ ≤ ‖realCompress K c x‖ := by
  have he : ⟪x,realCompress K c x⟫_ℝ = ‖x‖^2 := by
    change ⟪x,K.starProjection (c • x)⟫_ℝ = _
    rw [inner_project_real hx,real_inner_eq_re_inner ℂ,inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change (c * (↑‖x‖ : ℂ)^2).re = _
    simp [← Complex.ofReal_pow,hc]
  by_cases hh : x = 0
  · simp [hh]
  have h := real_inner_le_norm x (realCompress K c x)
  rw [he,pow_two] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hh)

theorem realCompress_closed {K : Submodule ℝ H} [K.HasOrthogonalProjection] {c : ℂ}
    (hc : c.re = 1) {D : Set H} (hs : D ⊆ K) (hd : IsClosed D) :
    IsClosed (realCompress K c '' D) := by
  apply isClosed_of_closure_subset
  intro y h
  obtain ⟨f,hf,hy⟩ := mem_closure_iff_seq_limit.mp h
  choose v hv he using hf
  have ht : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    have h := hN n hn m hm
    rw [← he n,← he m,dist_eq_norm,← map_sub] at h
    rw [dist_eq_norm]
    exact (compress_lower hc (K.sub_mem (hs (hv n)) (hs (hv m)))).trans_lt h
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete ht
  refine ⟨u,hd.mem_of_tendsto hu (Eventually.of_forall hv),?_⟩
  have he' : Tendsto (fun n => K.starProjection (c • v n)) atTop
      (𝓝 (K.starProjection (c • u))) :=
    (K.starProjection.continuous.tendsto _).comp (hu.const_smul c)
  exact tendsto_nhds_unique_of_eventuallyEq he' hy (Eventually.of_forall he)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {S : Set (H →L[ℂ] H)} {x y : H} {a b : H →L[ℂ] H}

open scoped RealSpace

/-- It suffices to check the supporting inequality in a dense real linear subspace of directions. -/
theorem real_hull_contains {K : Submodule ℝ H} [K.HasOrthogonalProjection] {V W : Set H}
    (hK : (K : Set H) ⊆ closure W) (hV : V ⊆ K)
    (he : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    (B : ℝ) (hb : ∀ w ∈ V, ‖w‖ ≤ B)
    (h : ∀ a ∈ W, ∃ w ∈ V, ⟪a,y⟫_ℝ ≤ ⟪a,w⟫_ℝ) :
    K.starProjection y ∈ V := by
  obtain ⟨v,hv',hmin⟩ := exists_norm_eq_iInf_of_complete_convex he hc.isComplete hv
    (K.starProjection y)
  let z := K.starProjection y-v
  have hz : z ∈ K := K.sub_mem (K.starProjection_apply_mem _) (hV hv')
  have hl (w) (hw : w ∈ V) : ⟪z,w⟫_ℝ ≤ ⟪z,v⟫_ℝ := by
    have h' := (norm_eq_iInf_iff_real_inner_le_zero hv hv').mp hmin w hw
    rw [inner_sub_right] at h'
    exact sub_nonpos.mp h'
  have h₁ (a) (ha : a ∈ W) : ⟪a,y⟫_ℝ ≤ ‖a-z‖*B + ⟪z,v⟫_ℝ := by
    obtain ⟨w,hw,h'⟩ := h a ha
    have h₂ := (real_inner_le_norm (a-z) w).trans (mul_le_mul_of_nonneg_left
      (hb _ hw) (norm_nonneg _))
    rw [inner_sub_left] at h₂
    linarith only [h',h₂,hl w hw]
  have h₂ : ⟪z,y⟫_ℝ ≤ ‖z-z‖*B + ⟪z,v⟫_ℝ := by
    apply closure_minimal (t := {a : H | ⟪a,y⟫_ℝ ≤ ‖a-z‖*B + ⟪z,v⟫_ℝ})
      (fun _ ha => h₁ _ ha) _ (hK hz)
    exact isClosed_le (by fun_prop) (by fun_prop)
  rw [sub_self,norm_zero,zero_mul,zero_add,← inner_project_real hz] at h₂
  have hz' : ⟪z,z⟫_ℝ ≤ 0 := by
    change ⟪z,K.starProjection y-v⟫_ℝ ≤ 0
    rw [inner_sub_right]
    exact sub_nonpos.mpr h₂
  rw [real_inner_self_eq_norm_sq] at hz'
  have hh : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  exact (sub_eq_zero.mp hh).symm ▸ hv'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {S : Set (H →L[ℂ] H)} {x y : H} {a b : H →L[ℂ] H}

open scoped RealSpace

/-- Weighted real orthogonal projection. The complex scalar c need only have real part 1. -/
theorem solve_real_compression (c : ℂ) (hc : c.re = 1) (x : H)
    (hb : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S)) (hn : ‖b‖ ≤ 1) :
    ∃ a ∈ StarSubalgebra.centralizer ℂ S, star a = a ∧ ‖a‖ ≤ 1 ∧
      ∀ T ∈ StarSubalgebra.centralizer ℂ S, star T = T →
        ⟪T x,b x⟫_ℝ = ⟪T x,c • a x⟫_ℝ := by
  let M := StarSubalgebra.centralizer ℂ S
  let W := saVectors M x
  let K := W.topologicalClosure
  let _ : CompleteSpace K := W.isClosed_topologicalClosure.completeSpace_coe
  let D := saBallAt M x
  have hd : D ⊆ K := fun _ h => W.le_topologicalClosure (saBallAt_sub h)
  let V := realCompress K c '' D
  have hv : K.starProjection (b x) ∈ V := by
    apply real_hull_contains (W := (W : Set H)) (B := ‖K.starProjection‖*(‖c‖*‖x‖))
    · rw [show (K : Set H) = closure (W : Set H) from W.topologicalClosure_coe]
    · rintro _ ⟨w,_,rfl⟩
      exact K.starProjection_apply_mem _
    · have he : (0 : H) ∈ D := ⟨0,M.zero_mem,by simp⟩
      exact ⟨_,mem_image_of_mem _ he⟩
    · exact realCompress_closed hc hd (saBallAt_closed _ _)
    · exact (saBallAt_convex M x).linear_image (realCompress K c)
    · rintro _ ⟨_,⟨a,_,_,ha,rfl⟩,rfl⟩
      apply (K.starProjection.le_opNorm (c • a x)).trans
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((a.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
        (norm_nonneg _)) (norm_nonneg _)
    · rintro _ ⟨a,ha,hs,rfl⟩
      obtain ⟨U,hu,hu',hU,h⟩ := weighted_support c hc x ha hs hb hn
      have he : a x ∈ K := W.le_topologicalClosure ⟨a,ha,hs,rfl⟩
      have hf : U x ∈ D := ⟨U,hu,hu',hU,rfl⟩
      refine ⟨_,mem_image_of_mem _ hf,?_⟩
      change ⟪a x,b x⟫_ℝ ≤ ⟪a x,K.starProjection (c • U x)⟫_ℝ
      rwa [inner_project_real he]
  obtain ⟨_,⟨a,ha,hs,he,rfl⟩,ht⟩ := hv
  refine ⟨a,ha,hs,he,?_⟩
  intro T hT hT'
  have ht' : T x ∈ K := W.le_topologicalClosure ⟨T,hT,hT',rfl⟩
  change K.starProjection (c • a x) = K.starProjection (b x) at ht
  rw [← inner_project_real ht',← ht,inner_project_real ht']

end PureSW
end