import SWStart.MvNDiagonal
import SWStart.UniformDetection

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_copies_double :
    commutantAlgebra (commutantAlgebra (B.map (copiesRep σ))) =
      (commutantAlgebra (commutantAlgebra (B.map σ))).map (repeatHom H) := by
  let R := commutantAlgebra (B.map σ)
  apply le_antisymm
  · intro T hT
    apply amplified_double R
    intro U hU
    exact (commutant_iff.mp hT U (commutant_iff.mpr (by
      rintro _ ⟨b,hb,rfl⟩
      have hc : σ b ∈ commutantAlgebra R := commutant_iff.mpr
        (fun z hz => (commutant_iff.mp hz _ ⟨b,hb,rfl⟩).symm)
      exact hU _ ⟨σ b,hc,rfl⟩))).symm
  · rintro _ ⟨p,hp,rfl⟩
    apply commutant_iff.mpr
    intro T ht
    apply copies_ext
    intro j x
    apply lp.ext
    funext i
    let S := (slot i : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap.adjoint.comp
      (T.comp (slot j).toContinuousLinearMap)
    have hs (v : H) : S v = T (slot j v) i := slot_adjoint i _
    have he : Commute p S := by
      apply commutant_iff.mp hp
      apply commutant_iff.mpr
      rintro _ ⟨a,ha,rfl⟩
      apply ContinuousLinearMap.ext
      intro v
      change S (σ a v) = σ a (S v)
      rw [hs,hs,← copies_slot]
      have heq : T (copiesRep σ a (slot j v)) = copiesRep σ a (T (slot j v)) :=
        DFunLike.congr_fun (commutant_iff.mp ht _ ⟨a,ha,rfl⟩).eq (slot j v)
      rw [heq]
      rfl
    have heq : p (S x) = S (p x) := DFunLike.congr_fun he.eq x
    rw [hs,hs] at heq
    change (repeatOp p (T (slot j x))) i = (T (repeatOp p (slot j x))) i
    rw [repeat_slot]
    exact heq

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_tracial_corner [SeparableSpace H] (hf : FactorImage (B.map σ))
    (hr : MvNProj (commutantAlgebra (B.map σ)) r)
    (hfin : MvNFinite (commutantAlgebra (B.map σ)) r) (hne : r≠0) :
    ∃ y : Copies H, ‖y‖=1 ∧ TracialCorner B (copiesRep σ) y := by
  have hf' := commutant_factor (commutant_factor hf)
  obtain ⟨y,hy,hyr,hc⟩ := mvn_corner_fixed hf' hr hfin hne
  let δ := repeatHom H
  have hs : star (δ r)=δ r := by rw [← map_star,hr.sa]
  have hi : δ r*δ r=δ r := by rw [← map_mul,hr.sq]
  have hδ : δ r y=y := hyr
  have he (v : Copies H) : ⟪y,δ r v⟫_ℂ=⟪y,v⟫_ℂ := by
    calc _ = ⟪δ r y,v⟫_ℂ := by rw [adj_pair,hs]
         _ = _ := by rw [hδ]
  refine ⟨y,hy,?_⟩
  unfold TracialCorner
  rw [mvn_copies_double B σ]
  refine ⟨δ r,⟨r,hr.mem,rfl⟩,hs,hi,hδ,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  have h₁ : Commute (r*a*r) r := by
    change r*a*r*r=r*(r*a*r)
    rw [mul_assoc (r*a) r,hr.sq,← mul_assoc,← mul_assoc,hr.sq]
  have h₂ := hc b hb (r*a*r) (mul_mem (mul_mem hr.mem ha) hr.mem) h₁
  change ⟪y,δ (r*a*r*b) y⟫_ℂ=⟪y,δ (b*(r*a*r)) y⟫_ℂ at h₂
  simp only [map_mul,mul_apply_eq_comp,he,hδ] at h₂
  exact h₂

theorem mvn_finite_right_trace [SeparableSpace H] [IsClosed (B : Set A)]
    (hf : FactorImage (B.map σ))
    (hr : MvNProj (commutantAlgebra (B.map σ)) r)
    (hfin : MvNFinite (commutantAlgebra (B.map σ)) r) (hne : r≠0) :
    ∃ y : Copies H, ‖y‖=1 ∧ RightTrace B (copiesRep σ) y := by
  obtain ⟨y,hy,h⟩ := mvn_tracial_corner B σ hf hr hfin hne
  exact ⟨y,hy,right_of_left B (copiesRep σ) h⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_inputs_double_infinite (hin : FactorInputs B σ) :
    MvNInfiniteSupply (commutantAlgebra (commutantAlgebra (B.map σ))) := by
  let _ : SeparableSpace H := hin.2.2.2.1
  have hf := hin.2.2.2.2.2.2.1
  let R := commutantAlgebra (B.map σ)
  have hi (p) (hp : MvNProj R p) (hn : p≠0) : ¬ MvNFinite R p := by
    intro hfin
    obtain ⟨y,hy,h⟩ := mvn_tracial_corner B σ hf hp hfin hn
    exact exclude_trace_corner B σ hin y hy h
  exact fun p hp hs hq hn =>
    mvn_infinite_copies (commutant_factor (commutant_factor hf)) hi ⟨hp,hs,hq⟩ hn

theorem mvn_amplify_supply (h : MvNInfiniteSupply C) :
    MvNInfiniteSupply (C.map (repeatHom H)) := by
  let δ := repeatHom H
  rintro _ ⟨p,hp,rfl⟩ hs hq hn
  have hs' : star p=p := repeatHom_inj (by rw [map_star]; exact hs)
  have hq' : p*p=p := repeatHom_inj (by rw [map_mul]; exact hq)
  have hn' : p≠0 := fun he => hn (by rw [he,map_zero])
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := h p hp hs' hq' hn'
  refine ⟨fun i => δ (U i),fun i => ⟨_,hU i,rfl⟩,?_,?_,?_⟩
  · intro i
    change star (δ (U i))*δ (U i)=1
    rw [← map_star,← map_mul,h₁,map_one]
  · intro i
    change δ p*δ (U i)=δ (U i)
    rw [← map_mul,h₂]
  · intro i j hij
    change star (δ (U i))*δ (U j)=0
    rw [← map_star,← map_mul,h₃ i j hij,map_zero]

theorem mvn_inputs_copies_double_infinite (hin : FactorInputs B σ) :
    MvNInfiniteSupply (commutantAlgebra (commutantAlgebra (B.map (copiesRep σ)))) := by
  rw [mvn_copies_double B σ]
  exact mvn_amplify_supply (mvn_inputs_double_infinite B σ hin)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_separating_of_supply [SeparableSpace H]
    (hn : (1 : H →L[ℂ] H)≠0)
    (h : MvNInfiniteSupply (commutantAlgebra C)) : SeparatingUnit C := by
  obtain ⟨U,hU,h₁,_,h₂⟩ := h 1 (one_mem _) (star_one _) (one_mul _) hn
  let v := denseSeq H
  let w (i) := (‖v i‖ : ℂ)⁻¹ • v i
  have hw (i) : ‖w i‖≤1 := by
    by_cases he : v i=0
    · simp [w,he]
    exact (norm_smul_inv_norm (𝕜 := ℂ) he).le
  let f (i : ℕ) := ((1/2 : ℂ)^i) • U i (w i)
  have hf : Summable f := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    intro i
    unfold f
    rw [norm_smul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
    apply mul_le_of_le_one_right (by positivity)
    have hk : ‖U i‖≤1 := (mvn_link_of_square mvn_one (hU i) (h₁ i)).bound
    exact ((U i).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hk).trans (hw i))
  let z := ∑' i, f i
  have hk (i) : star (U i) z=((1/2 : ℂ)^i) • w i := by
    apply (hf.hasSum.mapL (star (U i))).unique
    have he : (fun j => star (U i) (f j)) =
        (fun j => if j=i then ((1/2 : ℂ)^i) • w i else 0) := by
      funext j
      unfold f
      rw [map_smul,← mul_apply_eq_comp]
      by_cases h' : j=i
      · rw [ite_eq_left h',h',h₁,one_apply_eq_self]
      rw [ite_eq_right h',h₂ _ _ (Ne.symm h'),zero_apply,smul_zero]
    rw [he]
    exact hasSum_ite_eq _ _
  have ha (T) (hT : T ∈ C) (ht : T z=0) : T=0 := by
    apply mvn_zero_on_dense
    intro i
    have hc := commutant_iff.mp (show star (U i) ∈ commutantAlgebra C from star_mem (hU i)) T hT
    have he : T (star (U i) z)=0 := by
      rw [← mul_apply_eq_comp,hc.eq.symm,mul_apply_eq_comp,ht,map_zero]
    rw [hk,map_smul] at he
    have he' : T (w i)=0 := (smul_eq_zero.mp he).resolve_left (by norm_num)
    have hev : T (v i)=0 := by
      by_cases hv : v i=0
      · rw [hv,map_zero]
      unfold w at he'
      rw [map_smul] at he'
      exact (smul_eq_zero.mp he').resolve_left (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hv))
    exact (norm_eq_zero.mpr hev).le.trans zero_le_one
  have hz : z≠0 := fun h' => hn (ha 1 (one_mem _) (by rw [h',map_zero]))
  refine ⟨(‖z‖ : ℂ)⁻¹ • z,norm_smul_inv_norm (𝕜 := ℂ) hz,?_⟩
  intro T hT he
  rw [map_smul] at he
  exact ha T hT ((smul_eq_zero.mp he).resolve_left (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz)))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_exclude_copies_masa (hin : FactorInputs B σ) :
    ¬ HasCentralizedMASA (commutantAlgebra (B.map (copiesRep σ))) := by
  let _ : IsClosed (B : Set A) := hin.1
  rintro ⟨x,hx,D,hD,ha,hm,hc⟩
  let F := {p | p ∈ D ∧ star p=p ∧ p*p=p}
  apply exclude_restriction_family B σ hin hx
  refine ⟨F,?_,?_,fun p hp T ht => hc p hp.1 T ht⟩
  · intro p hp
    refine ⟨hp.2.1,hp.2.2,?_,fun q hq => ha p hp.1 q hq.1⟩
    intro b
    exact commutant_iff.mp (hD hp.1) _ ⟨b.val,b.property,rfl⟩
  · intro p hs hi hr he
    refine ⟨masa_projection_test hD ha hm ?_ (fun d hd hs hi => he d ⟨hd,hs,hi⟩),hs,hi⟩
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hr _ hb

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_inputs_copies_separating (hin : FactorInputs B σ) :
    SeparatingUnit (commutantAlgebra (B.map (copiesRep σ))) := by
  let _ : SeparableSpace H := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  obtain ⟨x,hx⟩ := hin.2.2.2.2.1
  have hn : (1 : Copies H →L[ℂ] Copies H)≠0 := by
    intro he
    have hh := DFunLike.congr_fun he (slot 0 x)
    rw [one_apply_eq_self,zero_apply] at hh
    have ht := ((slot 0).norm_map x).trans hx
    rw [hh,norm_zero] at ht
    exact zero_ne_one ht
  exact mvn_separating_of_supply hn (mvn_inputs_copies_double_infinite B σ hin)

theorem mvn_inputs_copies_infinite (hin : FactorInputs B σ) :
    MvNInfiniteSupply (commutantAlgebra (B.map (copiesRep σ))) := by
  let _ : SeparableSpace H := hin.2.2.2.1
  let _ : SeparableSpace (Copies H) := copies_separable
  have hf := commutant_factor (copies_factor B hin.2.2.2.2.2.2.1)
  refine (mvn_diagonal_or_infinite hf).resolve_left ?_
  exact fun hd => mvn_exclude_copies_masa B σ hin
    (realize_diagonal (mvn_inputs_copies_separating B σ hin) hd)

universe u

/-- Both cases with a normal trace on a corner have been ruled out. -/
theorem mvn_no_trace_of_infinite
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (D : StarSubalgebra ℂ (K →L[ℂ] K)),
      FactorImage (commutantAlgebra D) → SeparatingUnit (commutantAlgebra D) →
        MvNInfiniteSupply (commutantAlgebra D) →
        MvNInfiniteSupply (commutantAlgebra (commutantAlgebra D)) →
        NormalDiagonal (commutantAlgebra D)) :
    NoTraceStep.{u} := by
  intro E _ F K _ _ _ π hin _ _ _ _ _
  let _ : SeparableSpace K := hin.2.2.2.1
  let _ : SeparableSpace (Copies K) := copies_separable
  have hf := commutant_factor (copies_factor F hin.2.2.2.2.2.2.1)
  have hs := mvn_inputs_copies_separating F π hin
  have hd := h _ _ hf hs (mvn_inputs_copies_infinite F π hin)
    (mvn_inputs_copies_double_infinite F π hin)
  exact (mvn_exclude_copies_masa F π hin (realize_diagonal hs hd)).elim

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (σ : Rep A H)

theorem mvn_inputs_infinite (hin : FactorInputs B σ) :
    MvNInfiniteSupply (commutantAlgebra (B.map σ)) := by
  intro p hp hs hi hn
  let q := blockUnit (H := H) 0
  obtain ⟨hqs,_,hqx⟩ := initial_cut H
  have hq (x : Copies H) : q x=slot 0 (x 0) := block_apply 0 _
  have hqi : q*q=q := by
    apply ContinuousLinearMap.ext
    intro x
    change q (q x)=q x
    rw [hq x]
    exact hqx _
  let δ := repeatHom H
  let e := q*δ p
  have hc : Commute q (δ p) := block_commute 0 p
  have he : e ∈ commutantAlgebra (B.map (copiesRep σ)) := by
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact (block_commute 0 (σ b)).mul_left
      ((commutant_iff.mp hp _ ⟨b,hb,rfl⟩).map δ)
  have hes : star e=e := by
    unfold e
    rw [star_mul,← map_star,hs,hqs,hc.eq]
  have hei : e*e=e := by
    unfold e
    rw [← mul_assoc,mul_assoc q (δ p),hc.eq.symm,← mul_assoc,hqi,mul_assoc,← map_mul,hi]
  have hem (x : Copies H) : e x=slot 0 (p (x 0)) := hq (δ p x)
  have hen : e≠0 := by
    intro h
    apply hn
    apply ContinuousLinearMap.ext
    intro x
    apply (slot 0 : H →ₗᵢ[ℂ] Copies H).injective
    have h' := hem (slot 0 x)
    rw [h,zero_apply,slot_eq 0 x,lp.coeFn_single,Pi.single_eq_same] at h'
    rw [zero_apply,map_zero]
    exact h'.symm
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := mvn_inputs_copies_infinite B σ hin e he hes hei hen
  let S := (slot 0 : H →ₗᵢ[ℂ] Copies H).toContinuousLinearMap
  let V (i) := S.adjoint.comp ((U i).comp S)
  have hv (i) (x : H) : V i x=U i (slot 0 x) 0 := slot_adjoint 0 _
  have hfix (i) (x : H) : slot 0 (p (V i x))=U i (slot 0 x) := by
    rw [hv,← hem,← mul_apply_eq_comp,h₂]
  have hslot (i) (x : H) : U i (slot 0 x)=slot 0 (V i x) := by
    rw [hv]
    change U i (slot 0 x)=slot 0 (U i (slot 0 x) 0)
    rw [← hfix i x,slot_eq 0 (p (V i x)),lp.coeFn_single,Pi.single_eq_same]
    rfl
  have hprod (i j) (x y : H) :
      ⟪x,(star (V i)*V j) y⟫_ℂ = ⟪slot 0 x,(star (U i)*U j) (slot 0 y)⟫_ℂ := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← adj_pair,← adj_pair,hslot,hslot]
    exact ((slot 0 : H →ₗᵢ[ℂ] Copies H).inner_map_map (V i x) (V j y)).symm
  refine ⟨V,?_,?_,?_,?_⟩
  · intro i
    apply commutant_iff.mpr
    rintro _ ⟨a,ha,rfl⟩
    apply ContinuousLinearMap.ext
    intro x
    apply (slot 0 : H →ₗᵢ[ℂ] Copies H).injective
    change slot 0 (V i (σ a x))=slot 0 (σ a (V i x))
    rw [← hslot,← copies_slot,← copies_slot,← hslot]
    exact DFunLike.congr_fun (commutant_iff.mp (hU i) _ ⟨a,ha,rfl⟩).eq _
  · intro i
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [hprod,h₁,one_apply_eq_self,one_apply_eq_self]
    exact (slot 0 : H →ₗᵢ[ℂ] Copies H).inner_map_map x y
  · intro i
    apply ContinuousLinearMap.ext
    intro x
    exact (slot 0 : H →ₗᵢ[ℂ] Copies H).injective ((hfix i x).trans (hslot i x))
  · intro i j hij
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [hprod,h₃ i j hij,zero_apply,zero_apply,inner_zero_right,inner_zero_right]

end PureSW
end
