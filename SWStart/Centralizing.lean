import SWStart.OrthogonalWidth

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ} (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem supports_of_orthogonal (x : Fin m → H)
    (h : ∀ i j, j ≠ i → ∀ T ∈ commutantAlgebra (B.map τ), ⟪T (x i),x j⟫_ℂ = 0) :
    SeparatedSupports B τ x := by
  intro i
  let C := commutantAlgebra (B.map τ)
  let X : Set H := {v | ∃ a ∈ C, v = a (x i)}
  let M := Submodule.span ℂ X
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let q := K.starProjection
  have inv (R : H →L[ℂ] H) (h : MapsTo R X X) : MapsTo R (K : Set H) K := by
    have hm : MapsTo R (M : Set H) M := by
      intro v hv
      change v ∈ Submodule.span ℂ X at hv
      induction hv using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span (h ha)
      | zero => rw [map_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
    exact hm.closure R.continuous
  have hc (R : H →L[ℂ] H) (h : MapsTo R X X) (hs : MapsTo (star R : H →L[ℂ] H) X X) :
      Commute q R := by
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (R x) = R (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv R h (K.starProjection_apply_mem _))
    rw [← map_sub]
    apply (Submodule.mem_orthogonal K _).mpr
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (inv (star R) hs hy)
  have hl (R : H →L[ℂ] H) (hr : R ∈ C) : MapsTo R X X := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨R*a,C.mul_mem hr ha,rfl⟩
  have hs : IsStarProjection q := isStarProjection_starProjection
  refine ⟨q,fun T ht => (hc T (hl T (commutant_iff.mpr ht))
    (hl _ (star_mem (show T ∈ C from commutant_iff.mpr ht)))).symm,
    hs.2.star_eq,hs.1,Submodule.starProjection_eq_self_iff.mpr
      (M.le_topologicalClosure (Submodule.subset_span ⟨1,C.one_mem,rfl⟩)),?_⟩
  intro j hj
  apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
  apply (Submodule.mem_orthogonal K _).mpr
  apply closure_minimal (s := (M : Set H)) _ (isClosed_eq
    (continuous_id.inner (𝕜 := ℂ) continuous_const) continuous_const)
  intro y hy
  change y ∈ Submodule.span ℂ X at hy
  change ⟪y,x j⟫_ℂ = 0
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    exact h i j hj u hu
  | zero => rw [inner_zero_left]
  | add a b _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
  | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]

/-- Test the centralizer condition for a vector state only on the commutant. -/
def CentralizesAt (x : H) (p : H →L[ℂ] H) : Prop :=
  ∀ T ∈ commutantAlgebra (B.map τ), ⟪x,p (T x)⟫_ℂ = ⟪x,T (p x)⟫_ℂ

theorem supports_of_centralizer {v : Fin m → H →L[ℂ] H} (hv : IsoPartition v)
    (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ)) (x : H)
    (hc : ∀ i, CentralizesAt B τ x (v i*star (v i))) :
    SeparatedSupports B τ (fun i => star (v i) x) := by
  apply supports_of_orthogonal
  intro i j hj T ht
  let R := commutantAlgebra (B.map τ)
  let U := v i*star T*star (v j)
  have ht' : star T ∈ R := star_mem ht
  have hj' : star (v j) ∈ R := star_mem (hr j)
  have hu : U ∈ R := R.mul_mem (R.mul_mem (hr i) ht') hj'
  have h₁ : (v i*star (v i))*U = U := by
    unfold U
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (star (v i)),hv.iso,mul_one]
  have h₂ : U*(v i*star (v i)) = 0 := by
    unfold U
    rw [← mul_assoc,mul_assoc _ (star (v j)),hv.orth _ _ hj,mul_zero,zero_mul]
  have he := hc i U hu
  rw [← mul_apply_eq_comp,h₁,← mul_apply_eq_comp U,h₂,zero_apply,inner_zero_right] at he
  rw [adj_pair,adj_pair,star_star]
  exact he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ} {P : Fin m → H →L[ℂ] H} {u v : H →L[ℂ] H}
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

/-- Keep track of the indices and ranges of the isometries to transport centralizing vectors. -/
theorem pad_ranges (h : SplitPair u v) (hp : Partition P)
    (hc : ∀ i, ∀ b ∈ B, Commute (P i) (ρ b))
    (hu : ∀ a, Commute u (ρ a)) (hv : ∀ a, Commute v (ρ a))
    {w : Fin m → H →L[ℂ] H} (hw : IsoPartition w)
    (hwc : ∀ i a, Commute (w i) (ρ a)) :
    ∃ R : Fin m → H →L[ℂ] H, Partition R ∧
      (∃ t : Fin m → H →L[ℂ] H, IsoPartition t ∧
        (∀ i, t i*star (t i) = R i) ∧ (∀ i, t i ∈ commutantAlgebra (B.map ρ))) ∧
      ∀ i, R i*u = u*P i := by
  let Q := fun i => w i*star (w i)
  let R := padCut u v P Q
  have hr : Partition R := pad_partition h hp (range_partition hw)
  have he (i : Fin m) : star (v*w i)*(v*w i) = 1 := by
    rw [star_mul,mul_assoc,← mul_assoc (star v),h.right,one_mul,hw.iso]
  have hri (i : Fin m) : R i*(v*w i) = v*w i := by
    unfold R
    rw [← mul_assoc,pad_right h,mul_assoc]
    unfold Q
    rw [mul_assoc (w i),hw.iso,mul_one]
  have hs {t : H →L[ℂ] H} (ht : ∀ a, Commute t (ρ a)) (a) : Commute (star t) (ρ a) := by
    have he := congrArg star (ht (star a)).eq
    rw [star_mul,star_mul,← map_star,star_star] at he
    exact he.symm
  have hrc (i : Fin m) (b) (hb : b ∈ B) : Commute (R i) (ρ b) :=
    (((hu b).mul_left (hc i b hb)).mul_left (hs hu b)).add_left
      (((hv b).mul_left ((hwc i b).mul_left (hs (hwc i) b))).mul_left (hs hv b))
  choose t ht htr htc using fun i =>
    absorb_projection (he i) (hr.self i) (hr.square i) (hri i)
  refine ⟨R,hr,⟨t,iso_of_ranges hr ht htr,htr,?_⟩,pad_left h P Q⟩
  · intro i
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    change Commute (t i) (ρ b)
    apply htc i
    · exact (hrc i b hb).symm
    · exact ((hv b).mul_left (hwc i b)).symm
    · rw [← map_star]
      exact (hrc i _ (star_mem hb)).symm
    · rw [← map_star]
      exact ((hv _).mul_left (hwc i _)).symm

theorem approx_ranges (hm : ShiftModel ρ) (hz : m ≠ 0) (hp : Partition P)
    (hc : ∀ i, ∀ b ∈ B, Commute (P i) (ρ b)) :
    ∃ (Q : ℕ → Fin m → H →L[ℂ] H) (U : ℕ → H →L[ℂ] H), (∀ n, Partition (Q n)) ∧
      (∀ n, ∃ t : Fin m → H →L[ℂ] H, IsoPartition t ∧
        (∀ i, t i*star (t i) = Q n i) ∧ (∀ i, t i ∈ commutantAlgebra (B.map ρ))) ∧
      (∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (P i x))) ∧
      (∀ x, Tendsto (fun n => U n x) atTop (𝓝 x)) ∧
      (∀ n, star (U n)*U n = 1) ∧ (∀ n, U n ∈ commutantAlgebra (B.map ρ)) ∧
      ∀ n i, Q n i*U n = U n*P i := by
  obtain ⟨u,w,h,ht,hu,hw⟩ := hm.pair
  obtain ⟨v,hv,hc'⟩ := split_infinite ρ h hu hw m hz
  have hcomm (n : ℕ) (a : A) : Commute (widen (w^n) u) (ρ a) := by
    have hs : Commute (w^n) (ρ a) := (hw a).pow_left n
    have ha : Commute (star (w^n)) (ρ a) := by
      have he := congrArg star ((hw (star a)).pow_left n).eq
      rw [star_mul,star_mul,← map_star,star_star] at he
      exact he.symm
    exact ((Commute.one_left _).sub_left (hs.mul_left ha)).add_left ((hs.mul_left (hu a)).mul_left ha)
  choose Q hQ hf he using fun n => pad_ranges B ρ (split_widen h (iso_power h.right n)) hp hc
    (hcomm n) (fun a => ((hw a).pow_left n).mul_left (hw a)) hv hc'
  refine ⟨Q,fun n => widen (w^n) u,hQ,hf,pad_tendsto hQ (widen_tendsto h ht) he,
    widen_tendsto h ht,fun n => (split_widen h (iso_power h.right n)).left,?_,he⟩
  intro n
  apply commutant_iff.mpr
  rintro _ ⟨a,_,rfl⟩
  exact hcomm n a

theorem transport_centralizer {x : H} {p q U : H →L[ℂ] H}
    (hp : star p = p) (hq : star q = q) (hu : U ∈ commutantAlgebra (B.map ρ))
    (he : q*U = U*p) (hc : CentralizesAt B ρ x p) :
    CentralizesAt B ρ (U x) q := by
  intro T ht
  let R := commutantAlgebra (B.map ρ)
  have hus : star U ∈ R := star_mem hu
  have hh := hc _ (show star U*T*U ∈ R from R.mul_mem (R.mul_mem hus ht) hu)
  have he' := congrArg star he
  rw [star_mul,hq,star_mul,hp] at he'
  rw [adj_pair,adj_pair,← mul_apply_eq_comp (star U) q,he',mul_apply_eq_comp,
    ← mul_apply_eq_comp q U,he,mul_apply_eq_comp]
  exact hh

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

/-- Finite decompositions determine the extension, and all projections at every level centralize the same vector state. -/
def CentralizingDiagonal (π : Rep A H) (x : H) : Prop :=
  ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧ (∀ n, ∀ d ∈ D n, ∀ a, Commute d (π a)) ∧
    Determining π D ∧ ∃ (m : ℕ → ℕ) (P : ∀ n, Fin (m n) → H →L[ℂ] H),
      Levels D P ∧ ∀ n i, CentralizesAt B τ x (P n i)

theorem lock_centralizer [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {z : Xset B τ} {x : H} (hx : ‖x‖ = 1)
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    (hdiag : CentralizingDiagonal B τ (extRep B τ z) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → H →L[ℂ] H) (hv : IsoPartition v) (y : H), ‖y‖ = 1 ∧
      SeparatedSupports B τ (fun i => star (v i) y) ∧
      ∀ ρ : Fin m → Rep A H, (∀ i, ExtendsOn B τ (ρ i)) →
        dist (vectorFunctional (sumRep hv ρ) y) (vectorFunctional (extRep B τ z) x) < δ := by
  have hd : 0 < δ/4 := by positivity
  obtain ⟨V,hsub,hv,hz⟩ := mem_nhds_iff.mp (hcont (ball_mem_nhds _ hd))
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨D,hm,hc,hd',m,P,hp,hcen⟩ := hdiag
  have he : ExtendsOn B τ (extRep B τ z) := extRep_fix B τ z
  have hl := unique_of_determining B τ hsep he hm hc hd' hp
  obtain ⟨n,hn⟩ := neighborhood_layer B τ hm hl (z := z) rfl ho hz
  have hb (i : Fin (m n)) (b : A) (h : b ∈ B) : Commute (P n i) (τ b) := by
    rw [← he b h]
    exact hc _ _ (hp.mem n i) b
  have hn0 : m n ≠ 0 := by
    intro h
    have h₁ := partition_energy (hp.part n) x
    have hi : IsEmpty (Fin (m n)) := by rw [h];infer_instance
    simp [hx] at h₁
  obtain ⟨Q,S,hq,hfull,ht,hs,hi,hr,heq⟩ := approx_ranges B τ hshift hn0 (hp.part n) hb
  obtain ⟨k,hk,hk'⟩ := ((stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n)
    (hn n le_rfl)).and ((hs x).eventually (ball_mem_nhds x hd))).exists
  obtain ⟨v,hv,he',hm'⟩ := hfull k
  have hy : ‖S k x‖ = 1 := (iso_norm_apply (hi k) x).trans hx
  refine ⟨m n,v,hv,S k x,hy,supports_of_centralizer B τ hv hm' _ ?_,?_⟩
  · intro i
    rw [he']
    exact transport_centralizer B τ ((hp.part n).self i) ((hq k).self i) (hr k)
      (heq k i) (hcen n i)
  intro ρ hρ
  have ha : ExtendsOn B τ (sumRep hv ρ) := fun b hb =>
    sumRep_fixed hv _ _ _ (fun i => hρ i _ hb) (fun i =>
      commutant_iff.mp (hm' i) _ ⟨b,hb,rfl⟩)
  obtain ⟨w,hw⟩ := extRep_surjective B τ _ ha
  have hw' : w.val ∈ U := by
    apply hk
    rintro _ ⟨i,rfl⟩ a
    rw [hw,← he']
    exact range_projection_commutes hv ρ i a
  have h : dist (vectorFunctional (extRep B τ w) x) (vectorFunctional (extRep B τ z) x) < δ/4 :=
    hsub (show w.val ∈ U from hw')
  have h' := vector_perturbation (sumRep hv ρ) (NonUnitalStarAlgHom.norm_apply_le _) (S k x) x
    (vectorFunctional (sumRep hv ρ) (S k x)) (vectorFunctional (sumRep hv ρ) x)
    (fun _ => rfl) (fun _ => rfl)
  rw [hw] at h
  rw [← dist_eq_norm,hy,hx,← dist_eq_norm] at h'
  have h'' : dist (S k x) x < δ/4 := hk'
  apply lt_of_le_of_lt (dist_triangle _ (vectorFunctional (sumRep hv ρ) x) _)
  linarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem scale_vector_dist (π ρ : Rep A H) (x : H) (t : ℂ) :
    dist (vectorFunctional π (t • x)) (vectorFunctional ρ (t • x)) =
      ‖t‖^2*dist (vectorFunctional π x) (vectorFunctional ρ x) := by
  have he (σ : Rep A H) : vectorFunctional σ (t • x) =
      (star t*t) • vectorFunctional σ x := by
    ext a : 1
    rw [vector_at,map_smul,inner_smul_left,inner_smul_right,smul_apply,
      vector_at,smul_eq_mul,mul_assoc]
    rfl
  rw [he,he,dist_smul₀ (star t*t) (vectorFunctional π x) (vectorFunctional ρ x),norm_mul,norm_star,sq]

/-- At a point of continuity admitting a centralizing diagonal decomposition, the diameter of the extension vector functionals has no uniform positive lower bound. -/
theorem narrow_vectors [SeparableSpace A] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {z : Xset B τ} {x : H} (hx : ‖x‖ = 1)
    (hcont : ContinuousAt (fun w => vectorFunctional (extRep B τ w) x) z)
    (hdiag : CentralizingDiagonal B τ (extRep B τ z) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : H, ‖y‖ = 1 ∧ ∀ π ρ : Rep A H, ExtendsOn B τ π → ExtendsOn B τ ρ →
      dist (vectorFunctional π y) (vectorFunctional ρ y) < δ := by
  by_contra! hh
  have wide (y : H) : ∃ π ρ : Rep A H, ExtendsOn B τ π ∧ ExtendsOn B τ ρ ∧
      δ*‖y‖^2 ≤ dist (vectorFunctional π y) (vectorFunctional ρ y) := by
    by_cases hy : y = 0
    · exact ⟨τ,τ,fun _ _ => rfl,fun _ _ => rfl,by simp [hy]⟩
    have hp := norm_pos_iff.mpr hy
    obtain ⟨π,ρ,hp',hr',hl⟩ := hh _ (norm_smul_inv_norm (𝕜 := ℂ) hy)
    rw [scale_vector_dist,norm_inv,RCLike.norm_ofReal,abs_norm,
      inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hp)] at hl
    exact ⟨π,ρ,hp',hr',hl⟩
  obtain ⟨m,v,hv,y,hy,hs,hl⟩ := lock_centralizer B τ hsep hshift hx hcont hdiag
    (δ := δ/2) (by positivity)
  choose π ρ hp hr hw using fun i => wide (star (v i) y)
  have hd := dist_triangle_right (vectorFunctional (sumRep hv π) y)
    (vectorFunctional (sumRep hv ρ) y) (vectorFunctional (extRep B τ z) x)
  rw [partition_distance B τ hv y hs hp hr] at hd
  have hu := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)).trans hd
  have he := partition_energy (range_partition hv) y
  simp only [mul_apply_eq_comp,iso_norm_apply (hv.iso _),hy,one_pow] at he
  rw [← Finset.mul_sum,he,mul_one] at hu
  linarith [hl π hp,hl ρ hr]

end PureSW
end