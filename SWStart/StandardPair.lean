import SWStart.PairedColumns

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {I : Type*}

theorem pairGram_dense (f : I → H) (hf : ∀ v : H, (∀ i, ⟪f i,v⟫_ℂ = 0) → v = 0) :
    DenseRange (Finsupp.linearCombination ℂ f) := by
  let F := Finsupp.linearCombination ℂ f
  let M := (LinearMap.range F).topologicalClosure
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  intro v
  have hs : v - M.starProjection v = 0 := by
    apply hf
    intro i
    have hi : f i ∈ M := by
      apply (LinearMap.range F).le_topologicalClosure
      exact ⟨Finsupp.single i 1,by simp [F]⟩
    exact (Submodule.mem_orthogonal M _).mp
      (Submodule.sub_starProjection_mem_orthogonal v) _ hi
  change v ∈ M
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hs).symm

omit [CompleteSpace H] in
theorem pairGram_total_ext (f : I → H)
    (hf : ∀ v : H, (∀ i, ⟪f i,v⟫_ℂ = 0) → v = 0)
    {y z : H} (he : ∀ i, ⟪f i,y⟫_ℂ = ⟪f i,z⟫_ℂ) : y = z := by
  apply sub_eq_zero.mp
  exact hf _ (fun i => by rw [inner_sub_right,he,sub_self])

theorem pairGram_ext (f : I → H)
    (hf : ∀ v : H, (∀ i, ⟪f i,v⟫_ℂ = 0) → v = 0)
    {A B : H →L[ℂ] H} (he : ∀ i, A (f i) = B (f i)) : A = B := by
  apply star_injective
  apply ContinuousLinearMap.ext
  intro v
  apply pairGram_total_ext f hf
  intro i
  rw [← adj_pair,← adj_pair,he]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {I : Type*}

/-- Matching Gram matrices on two total systems determine a unitary. -/
theorem pairGram_unitary (f g : I → H)
    (hf : ∀ v : H, (∀ i, ⟪f i,v⟫_ℂ = 0) → v = 0)
    (hg : ∀ v : H, (∀ i, ⟪g i,v⟫_ℂ = 0) → v = 0)
    (he : ∀ i j, ⟪g i,g j⟫_ℂ = ⟪f i,f j⟫_ℂ) :
    ∃ U ∈ unitary (H →L[ℂ] H), ∀ i, U (f i) = g i := by
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hip (s t : I →₀ ℂ) : ⟪G s,G t⟫_ℂ = ⟪F s,F t⟫_ℂ := by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add,map_add,inner_add_left,inner_add_left,hv,hw]
    | single i c =>
      induction t using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => rw [map_add,map_add,inner_add_right,inner_add_right,hv,hw]
      | single j d =>
        simp only [G,F,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,he]
  have hb : ∃ C : ℝ, ∀ s, ‖G s‖ ≤ C * ‖F s‖ := by
    refine ⟨1,fun s => ?_⟩
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),hip]
  let U := G.extendOfNorm F
  have hu (i : I) : U (f i) = g i := by
    have hh : U (F (Finsupp.single i 1)) = G (Finsupp.single i 1) :=
      LinearMap.extendOfNorm_eq (pairGram_dense f hf) hb _
    simpa only [F,G,Finsupp.linearCombination_single,one_smul] using hh
  have hs (i : I) : star U (g i) = f i := by
    apply pairGram_total_ext f hf
    intro j
    rw [← adj_pair,hu,he]
  refine ⟨U,?_,hu⟩
  constructor
  · exact pairGram_ext f hf (fun i => by rw [mul_apply_eq_comp,hu,hs,one_apply_eq_self])
  · exact pairGram_ext g hg (fun i => by rw [mul_apply_eq_comp,hs,hu,one_apply_eq_self])

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

theorem pairGram_induce (C : StarSubalgebra ℂ (H →L[ℂ] H)) (w : H →L[ℂ] K)
    {u : K →L[ℂ] K} (hu : u ∈ unitary (K →L[ℂ] K))
    (hc : ∀ a ∈ C, Commute u (cornerPush w a)) (s t : C) (v y : K) :
    ⟪s.val (w.adjoint (u v)), t.val (w.adjoint (u y))⟫_ℂ =
      ⟪s.val (w.adjoint v), t.val (w.adjoint y)⟫_ℂ := by
  let b := star s.val * t.val
  have hb : b ∈ C := C.mul_mem (show star s.val ∈ C from star_mem s.property) t.property
  have he (v y : K) :
      ⟪s.val (w.adjoint v), t.val (w.adjoint y)⟫_ℂ =
      ⟪v,cornerPush w b y⟫_ℂ := by
    rw [adj_pair,ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [he,he,← mul_apply_eq_comp (cornerPush w b),← (hc b hb).eq,mul_apply_eq_comp,
    unitary_inner hu]

/-- A unitary commuting with the compressed algebra lifts to a unitary in
the original commutant. The compression itself need not be a representation. -/
theorem pairGram_lift (C : StarSubalgebra ℂ (H →L[ℂ] H)) (w : H →L[ℂ] K)
    {u : K →L[ℂ] K} (hu : u ∈ unitary (K →L[ℂ] K))
    (hc : ∀ a ∈ C, Commute u (cornerPush w a)) :
    ∃ U ∈ commutantAlgebra C, U ∈ unitary (H →L[ℂ] H) ∧
      ∀ v, U (w.adjoint v) = w.adjoint (u v) := by
  let O := {z : H // ∀ a : C, ∀ v : K, ⟪a.val (w.adjoint v),z⟫_ℂ = 0}
  let I := (C × K) ⊕ O
  let f : I → H := Sum.elim (fun j => j.1.val (w.adjoint j.2)) (fun j => j.val)
  let g : I → H := Sum.elim (fun j => j.1.val (w.adjoint (u j.2))) (fun j => j.val)
  have hf (y : H) (h : ∀ i, ⟪f i,y⟫_ℂ = 0) : y = 0 := by
    let v : O := ⟨y,fun a z => h (.inl (a,z))⟩
    exact inner_self_eq_zero.mp (show ⟪y,y⟫_ℂ = 0 from h (.inr v))
  have hg (y : H) (h : ∀ i, ⟪g i,y⟫_ℂ = 0) : y = 0 := by
    have hh (a : C) (z : K) : ⟪a.val (w.adjoint z),y⟫_ℂ = 0 := by
      have he : u (star u z) = z := by rw [← mul_apply_eq_comp,hu.2,one_apply_eq_self]
      have h' : ⟪a.val (w.adjoint (u (star u z))),y⟫_ℂ = 0 := h (.inl (a,star u z))
      rwa [he] at h'
    exact inner_self_eq_zero.mp (show ⟪y,y⟫_ℂ = 0 from h (.inr ⟨y,hh⟩))
  have he (i j : I) : ⟪g i,g j⟫_ℂ = ⟪f i,f j⟫_ℂ := by
    rcases i with ⟨a,v⟩ | i <;> rcases j with ⟨b,y⟩ | j
    · exact pairGram_induce C w hu hc a b v y
    · exact (j.property a (u v)).trans (j.property a v).symm
    · exact (inner_eq_zero_symm.mpr (i.property b (u y))).trans
        (inner_eq_zero_symm.mpr (i.property b y)).symm
    · rfl
  obtain ⟨U,hU,hf'⟩ := pairGram_unitary f g hf hg he
  have ha (a : C) (v : K) : U (a.val (w.adjoint v)) = a.val (w.adjoint (u v)) :=
    hf' (.inl (a,v))
  refine ⟨U,commutant_iff.mpr ?_,hU,ha 1⟩
  intro b hb
  apply pairGram_ext f hf
  rintro (⟨a,v⟩ | y)
  · change U (b (a.val (w.adjoint v))) = b (U (a.val (w.adjoint v)))
    rw [ha]
    exact ha (⟨b,hb⟩ * a) v
  · have hh (a : C) (v : K) : ⟪a.val (w.adjoint v),b y.val⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact y.property (star (⟨b,hb⟩ : C) * a) v
    change U (b y.val) = b (U y.val)
    rw [show U y.val = y.val from hf' (.inr y)]
    exact hf' (.inr ⟨b y.val,hh⟩)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

theorem pairGram_double {S : Set (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (h : T ∈ commutantAlgebra (commutantAlgebra (StarSubalgebra.centralizer ℂ S))) :
    T ∈ StarSubalgebra.centralizer ℂ S := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  have hb : a ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S) :=
    commutant_iff.mpr fun _ h => ((StarSubalgebra.mem_centralizer_iff ℂ).mp h _ ha).1
  exact ⟨(commutant_iff.mp h _ hb).eq.symm,
    (commutant_iff.mp h (star a) (star_mem hb)).eq.symm⟩

def pairGram_orbit (C : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H where
  carrier := range (fun a : C => a.val x)
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,rfl⟩
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    exact ⟨c • a,rfl⟩

theorem pairGram_proj (M : Submodule ℂ H) [CompleteSpace M] :
    star M.starProjection = M.starProjection ∧
      M.starProjection * M.starProjection = M.starProjection := by
  constructor
  · have he : M.starProjection =
        M.orthogonalProjectionOnto.adjoint.comp M.orthogonalProjectionOnto := by
      rw [Submodule.adjoint_orthogonalProjectionOnto]
      rfl
    rw [he,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · apply ContinuousLinearMap.ext
    intro v
    exact Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem v)

theorem pairGram_support (C : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    ∃ p ∈ commutantAlgebra C, star p = p ∧ p*p = p ∧ p x = x ∧
      ∀ y, p y = y ↔ y ∈ closure (range (fun a : C => a.val x)) := by
  let M := (pairGram_orbit C x).topologicalClosure
  let _ : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hs := pairGram_proj M
  have hM (a : H →L[ℂ] H) (ha : a ∈ C) : MapsTo a (M : Set H) M := by
    have h : MapsTo a (range (fun a : C => a.val x)) (range (fun a : C => a.val x)) := by
      rintro _ ⟨b,rfl⟩
      exact ⟨(⟨a,ha⟩ : C)*b,rfl⟩
    exact h.closure a.continuous
  have hx : x ∈ M := (pairGram_orbit C x).le_topologicalClosure ⟨1,rfl⟩
  refine ⟨M.starProjection,commutant_iff.mpr ?_,hs.1,hs.2,
    Submodule.starProjection_eq_self_iff.mpr hx,fun _ => Submodule.starProjection_eq_self_iff⟩
  intro a ha
  apply ContinuousLinearMap.ext
  intro y
  change M.starProjection (a y) = a (M.starProjection y)
  apply Submodule.eq_starProjection_of_mem_orthogonal (hM a ha (M.starProjection_apply_mem _))
  rw [← map_sub]
  apply (Submodule.mem_orthogonal M _).mpr
  intro v hv
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal M _).mp (Submodule.sub_starProjection_mem_orthogonal y)
    _ (hM (star a) (star_mem ha) hv)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

theorem pairGram_compact {p : H →L[ℂ] H} (hs : star p = p) (hi : p*p = p) :
    ∃ M : Submodule ℂ H, ∃ hM : CompleteSpace M,
      ∃ W : H →L[ℂ] M, ‖W‖ ≤ 1 ∧ (∀ y, W (W.adjoint y) = y) ∧
        (∀ v, W.adjoint (W v) = p v) := by
  let M := (p-1).ker
  let _ : CompleteSpace M := (p-1).isClosed_ker.completeSpace_coe
  have hm (v : H) : v ∈ M ↔ p v = v := by
    change (p-1) v = 0 ↔ _
    rw [sub_apply,one_apply_eq_self,sub_eq_zero]
  refine ⟨M,inferInstance,M.orthogonalProjectionOnto,M.orthogonalProjectionOnto_norm_le,
    ?_,?_⟩
  · intro y
    rw [Submodule.adjoint_orthogonalProjectionOnto,Submodule.subtypeL_apply]
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)
  · intro v
    rw [Submodule.adjoint_orthogonalProjectionOnto]
    change M.starProjection v = p v
    have hp : p v ∈ M := (hm _).mpr (DFunLike.congr_fun hi v)
    apply Submodule.eq_starProjection_of_mem_orthogonal hp
    apply (Submodule.mem_orthogonal M _).mpr
    intro y hy
    rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,hs,(hm _).mp hy,sub_self]

theorem pairGram_dense_image {D : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hw : ∀ v, w (w.adjoint v) = v) {x : H} (hx : w.adjoint (w x) = x)
    (h : ∀ y : K, w.adjoint y ∈ closure (range (fun a : C => a.val x)))
    (hm : ∀ a ∈ C, cornerPush w a ∈ D) :
    DenseRange (fun a : D => a.val (w x)) := by
  intro y
  rw [← hw y]
  have hs : IsClosed (w ⁻¹' closure (range (fun a : D => a.val (w x)))) :=
    isClosed_closure.preimage w.continuous
  apply closure_minimal _ hs (h y)
  rintro _ ⟨a,rfl⟩
  apply subset_closure
  refine ⟨⟨cornerPush w a.val,hm _ a.property⟩,?_⟩
  change w (a.val (w.adjoint (w x))) = w (a.val x)
  rw [hx]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

variable {p q a b : H →L[ℂ] H}

theorem pairGram_fix (hw : ∀ v, w (w.adjoint v) = v)
    (hc : ∀ v, w.adjoint (w v) = p (q v))
    (hs : star p = p) (hi : p*p = p) :
    (∀ y, p (w.adjoint y) = w.adjoint y) ∧ (∀ v, w (p v) = w v) := by
  have h (y : K) : p (w.adjoint y) = w.adjoint y := by
    have he : w.adjoint y = p (q (w.adjoint y)) := by
      simpa only [hw] using hc (w.adjoint y)
    calc
      p (w.adjoint y) = p (p (q (w.adjoint y))) := congrArg p he
      _ = _ := by rw [← mul_apply_eq_comp,hi,← he]
  refine ⟨h,fun v => ?_⟩
  apply ext_inner_left ℂ
  intro z
  rw [← ContinuousLinearMap.adjoint_inner_left w,← ContinuousLinearMap.adjoint_inner_left w,
    ← ContinuousLinearMap.adjoint_inner_left p,← ContinuousLinearMap.star_eq_adjoint,hs,h]

theorem pairGram_push_mul (hc : ∀ v, w.adjoint (w v) = p (q v))
    (hp : ∀ v, w (p v) = w v) (hq : ∀ y, q (w.adjoint y) = w.adjoint y)
    (ha : Commute a p) (hb : Commute b q) :
    cornerPush w a * cornerPush w b = cornerPush w (a*b) := by
  apply ContinuousLinearMap.ext
  intro v
  change w (a (w.adjoint (w (b (w.adjoint v))))) = w (a (b (w.adjoint v)))
  rw [hc,← mul_apply_eq_comp q,← hb.eq,mul_apply_eq_comp,hq,← mul_apply_eq_comp a p,
    ha.eq,mul_apply_eq_comp,hp]

theorem pairGram_push_star (w : H →L[ℂ] K) (a : H →L[ℂ] H) :
    star (cornerPush w a) = cornerPush w (star a) := by
  simp only [cornerPush,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

def pairGram_set (w : H →L[ℂ] K) (R : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set (K →L[ℂ] K) := cornerPush w '' (commutantAlgebra R : Set (H →L[ℂ] H))

theorem pairGram_images (hw : ∀ v, w (w.adjoint v) = v)
    (hc : ∀ v, w.adjoint (w v) = p (q v))
    (hp : p ∈ C) (hs : star p = p) (hi : p*p = p)
    (hq : q ∈ commutantAlgebra C) (ht : star q = q) (hj : q*q = q) :
    let D := StarSubalgebra.centralizer ℂ (pairGram_set w C)
    (∀ a ∈ C, cornerPush w a ∈ D) ∧
    (∀ b ∈ commutantAlgebra C, cornerPush w b ∈ commutantAlgebra D) := by
  have hc' (v : H) : w.adjoint (w v) = q (p v) := by
    rw [hc,← mul_apply_eq_comp,← (commutant_iff.mp hq _ hp).eq,mul_apply_eq_comp]
  obtain ⟨hp₁,hp₂⟩ := pairGram_fix hw hc hs hi
  obtain ⟨hq₁,hq₂⟩ := pairGram_fix hw hc' ht hj
  have hh (a : H →L[ℂ] H) (ha : a ∈ C) (b : H →L[ℂ] H)
      (hb : b ∈ commutantAlgebra C) :
      cornerPush w b * cornerPush w a = cornerPush w a * cornerPush w b := by
    rw [pairGram_push_mul hc hp₂ hq₁ (commutant_iff.mp hb _ hp)
      (commutant_iff.mp hq _ ha).symm,
      pairGram_push_mul hc' hq₂ hp₁ (commutant_iff.mp hq _ ha).symm
        (commutant_iff.mp hb _ hp), (commutant_iff.mp hb _ ha).eq]
  constructor
  · intro a ha
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨hh a ha b hb, by rw [pairGram_push_star]; exact hh a ha _ (star_mem hb)⟩
  · intro b hb
    exact commutant_iff.mpr fun _ h =>
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp h _ ⟨b,hb,rfl⟩).1

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

variable {x z : H}

theorem pairGram_supported (h : StableVec (PairedActions C) x z)
    {p q : H →L[ℂ] H} (hp : p ∈ C) (hs : star p = p) (hi : p*p = p) (hx : p x = x)
    (hq : q ∈ commutantAlgebra C) (ht : star q = q) (hj : q*q = q) (hy : q x = x) :
    p z = z ∧ q z = z := by
  have he (a : H →L[ℂ] H) (ha : a ∈ C) (sa : star a = a) (ia : a*a = a)
      (xa : a x = x) (b : H →L[ℂ] H) (hb : b ∈ commutantAlgebra C)
      (sb : star b = b) (ib : b*b = b) (xb : b x = x) : a z = b z := by
    obtain ⟨w,hw,hh⟩ := radem_reflect_dist ha sa ia hb sb ib
    by_contra hn
    have hd := dist_pos.mpr hn
    obtain ⟨t,ht,hs'⟩ := h _ hd
    have hl : dist (w x) x < t := by rw [hh,xa,xb,dist_self,mul_zero];exact ht
    specialize hs' w hw hl
    rw [hh] at hs'
    linarith
  exact ⟨he p hp hs hi hx 1 (commutantAlgebra C).one_mem (star_one _) (one_mul 1) rfl,
    (he 1 C.one_mem (star_one _) (one_mul 1) rfl q hq ht hj hy).symm⟩

theorem pairGram_iso (hw : ∀ v, w (w.adjoint v) = v) (y : K) : ‖w.adjoint y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    ContinuousLinearMap.adjoint_inner_left,hw]

set_option maxHeartbeats 450000 in
theorem pairGram_realImage {D : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hw : ∀ v, w (w.adjoint v) = v) (hn : ‖w‖ ≤ 1) (hx : w.adjoint (w x) = x)
    (hm : ∀ a ∈ C, cornerPush w a ∈ D) (h : RealImage C x z) : RealImage D (w x) (w z) := by
  intro t ht
  obtain ⟨a,ha,sa,na,he⟩ := h t ht
  refine ⟨_,hm a ha,by rw [pairGram_push_star,sa],?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖w (a (w.adjoint y))‖ ≤ 1*‖y‖
    apply (w.le_opNorm _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    exact (a.le_opNorm _).trans (by rw [pairGram_iso hw]; gcongr)
  · change dist (w z) (w (a (w.adjoint (w x)))) < t
    rw [hx]
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at he
    exact ((w.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)).trans_lt he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {C : StarSubalgebra ℂ (H →L[ℂ] H)} {w : H →L[ℂ] K}

variable {x z : H} {S : Set (H →L[ℂ] H)}

set_option maxHeartbeats 450000 in
theorem pairGram_stable
    (hw : ∀ v, w (w.adjoint v) = v)
    (hx : w.adjoint (w x) = x) (hz : w.adjoint (w z) = z)
    (hm : ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      cornerPush w a ∈ StarSubalgebra.centralizer ℂ
        (pairGram_set w (StarSubalgebra.centralizer ℂ S)))
    (h : StableVec (PairedActions (StarSubalgebra.centralizer ℂ S)) x z) :
    StableVec (PairedActions (StarSubalgebra.centralizer ℂ
      (pairGram_set w (StarSubalgebra.centralizer ℂ S)))) (w x) (w z) := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨u,hu,hu',v,hv,hv',rfl⟩ hnear
  let R := StarSubalgebra.centralizer ℂ S
  have huC (a : H →L[ℂ] H) (ha : a ∈ commutantAlgebra R) :
      Commute u (cornerPush w a) :=
    (((StarSubalgebra.mem_centralizer_iff ℂ).mp hu _
      (show cornerPush w a ∈ pairGram_set w R from ⟨a,ha,rfl⟩)).1).symm
  have hvC (a : H →L[ℂ] H) (ha : a ∈ R) : Commute v (cornerPush w a) :=
    commutant_iff.mp hv _ (hm _ ha)
  obtain ⟨U,hU,hU',hUw⟩ := pairGram_lift (commutantAlgebra R) w hu' huC
  obtain ⟨V,hV,hV',hVw⟩ := pairGram_lift R w hv' hvC
  have hdist (y : H) (hy : w.adjoint (w y) = y) :
      dist ((u*v) (w y)) (w y) = dist ((U*V) y) y := by
    rw [dist_eq_norm,dist_eq_norm,← pairGram_iso hw, map_sub,
      mul_apply_eq_comp,mul_apply_eq_comp,← hUw,← hVw,hy]
  rw [hdist _ hx] at hnear
  rw [hdist _ hz]
  exact ht _ ⟨U,pairGram_double hU,hU',V,hV,hV',rfl⟩ hnear

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe u

/-- Balanced pairs when the reference vector is cyclic for both algebras. -/
def StandardPairSymmetry : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (S : Set (K →L[ℂ] K)),
    let R := StarSubalgebra.centralizer ℂ S
    ∀ x : K, ‖x‖ = 1 →
    DenseRange (fun a : R => a.val x) →
    DenseRange (fun a : commutantAlgebra R => a.val x) →
    ∀ z : K, RealImage R x z → StableVec (PairedActions R) x z →
    ∀ a ∈ R, ⟪z,a x⟫_ℂ = ⟪x,a z⟫_ℂ

theorem standard_of_pairs (hs : PairSymmetry.{u}) : StandardPairSymmetry.{u} := by
  intro K _ _ _ _ S _ x hx _ _ z hz ht
  exact hs K S x hx z hz ht
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe u

set_option maxHeartbeats 850000 in
/-- Compression to the intersection of the two orbit closures reduces the
general statement to its cyclic and separating case. -/
theorem pair_symmetry_of_standard (hs : StandardPairSymmetry.{u}) : PairSymmetry.{u} := by
  intro K _ _ _ _ S x hx z hz ht a ha
  let R := StarSubalgebra.centralizer ℂ S
  obtain ⟨e,he',es,ei,ex,ed⟩ := pairGram_support (commutantAlgebra R) x
  have he : e ∈ R := pairGram_double he'
  obtain ⟨f,hf,fs,fi,fx,fd⟩ := pairGram_support R x
  have heq := (commutant_iff.mp hf e he).eq
  obtain ⟨ez,fz⟩ := pairGram_supported ht he es ei ex hf fs fi fx
  have hs' : star (e*f) = e*f := by rw [star_mul,es,fs,heq]
  have hi : e*f*(e*f) = e*f := by
    rw [← mul_assoc,mul_assoc e f e,heq,← mul_assoc e e f,ei,mul_assoc,fi]
  obtain ⟨M,hM,w,hn,hw,hp⟩ := pairGram_compact hs' hi
  have h₁ (v : K) : w.adjoint (w v) = e (f v) := hp v
  have h₂ (v : K) : w.adjoint (w v) = f (e v) := by
    rw [hp,← heq,mul_apply_eq_comp]
  have wx : w.adjoint (w x) = x := by rw [h₁,fx,ex]
  have wz : w.adjoint (w z) = z := by rw [h₁,fz,ez]
  obtain ⟨hr,hc⟩ := pairGram_images hw h₁ he es ei hf fs fi
  have hd₁ := pairGram_dense_image hw wx (fun y => (fd _).mp ((pairGram_fix hw h₂ fs fi).1 y)) hr
  have hd₂ := pairGram_dense_image hw wx (fun y => (ed _).mp ((pairGram_fix hw h₁ es ei).1 y)) hc
  have hx' : ‖w x‖ = 1 := by rw [← pairGram_iso hw,wx,hx]
  have h := hs M (pairGram_set w R) (w x) hx' hd₁ hd₂ (w z)
    (pairGram_realImage hw hn wx hr hz) (pairGram_stable hw wx wz hr ht) _ (hr _ ha)
  change ⟪w z,w (a (w.adjoint (w x)))⟫_ℂ = ⟪w x,w (a (w.adjoint (w z)))⟫_ℂ at h
  rwa [← ContinuousLinearMap.adjoint_inner_left w,← ContinuousLinearMap.adjoint_inner_left w,
    wx,wz] at h

theorem no_trace_of_standard_pairs (h : StandardPairSymmetry.{u}) : NoTraceStep.{u} :=
  no_trace_of_pairs (pair_symmetry_of_standard h)

theorem main_of_standard_pairs (h : StandardPairSymmetry.{u}) : MainStatement.{u} :=
  main_of_pairs (pair_symmetry_of_standard h)
end PureSW
end
