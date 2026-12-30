import SWStart.FrequencyColumns

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {p X Y : H →L[ℂ] H} {δ t : ℝ}

/-- If the weak limit commutes with the source algebra, only one vector
needs testing before cutting. -/
theorem RadSlice.near_commuting (hp : RadSlice X t p) (hs : star X = X)
    (hY : ‖Y‖ ≤ t/2) (hc : Commute p Y) (ht : 2 ≤ t)
    (hx : ‖x‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (he : ‖X x - Y x‖ ≤ δ) :
    ‖p x‖ ≤ 2*δ ∧ ‖X x‖ ≤ t := by
  have h₁ := (hp.contract (X x - Y x)).trans he
  rw [map_sub,← mul_apply_eq_comp p Y,hc.eq,mul_apply_eq_comp] at h₁
  have h₂ := (Y.le_opNorm (p x)).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have h₃ := hp.upper hs x
  have h₄ := Y.le_opNorm x
  rw [hx,mul_one] at h₄
  constructor
  · linarith only [norm_sub_norm_le (p (X x)) (Y (p x)),h₁,h₂,h₃,hd,
      mul_le_mul_of_nonneg_right ht (norm_nonneg (p x))]
  · linarith only [hY,h₄,he,hd',ht,norm_sub_norm_le (X x) (Y x)]

variable {α : Type*} {a : α → ι → H →L[ℂ] H} {c : ℝ}

omit [DecidableEq ι] in
theorem radFreq_center_mix
    (hc : Y x ∈ closure (convexHull ℝ (range (fun i => radWeight (a i) x))))
    (hm : ∀ i, c ≤ (∑ k, ‖a i k x‖^2))
    (he : ∀ i, (∑ k, ‖radFreq j r x (a i k)‖^2) ≤ δ)
    (hd : 0 < δ) :
    ∃ (K : Type) (_ : Fintype K) (u : K → α) (w : K → ℝ),
      c ≤ (∑ k, ‖radMix a u w k x‖^2) ∧
      (∑ k, ‖radFreq j r x (radMix a u w k)‖^2) ≤ δ ∧
      ‖radWeight (radMix a u w) x - Y x‖ ≤ δ := by
  obtain ⟨Z,hZ,h⟩ := Metric.mem_closure_iff.mp hc δ hd
  obtain ⟨K,hK,w,W,hw,h₁,hW,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hZ
  choose u hu using hW
  refine ⟨K,hK,u,w,?_,?_,?_⟩
  · rw [radMass_mix _ _ hw]
    exact le_trans (by rw [← Finset.sum_mul,h₁,one_mul]) (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hm (u i)) (hw i)))
  · rw [radFreq_mix _ _ _ _ hw]
    exact (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (he (u i)) (hw i))).trans (by rw [← Finset.sum_mul,h₁,one_mul])
  · rw [radWeight_mix _ _ hw]
    rw [dist_comm,dist_eq_norm] at h
    simpa only [hu] using h.le
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- A vector convex-hull hypothesis for bounded recovery. The limit may be a
central expectation, with no operator-norm bound on the original orbit. -/
theorem radFreq_center_recover
    (hm : ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      j.mirror a ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hj : j.J x = x) (hx : ‖x‖ = 1) (hc : 0 < c)
    {t ε : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (M : ℝ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type uα) (I : Type uI) [Fintype I]
      (a : α → I → H →L[ℂ] H), (∀ n i, a n i ∈ R) →
      ∀ Y ∈ commutantAlgebra R, ‖Y‖ ≤ t/2 →
      Y x ∈ closure (convexHull ℝ (range (fun i => radWeight (a i) x))) →
      (∀ n, c ≤ ∑ i, ‖a n i x‖^2) →
      ∀ r : ℝ, 0 < r → r ≤ M →
      (∀ n, (∑ i, ‖radFreq j r x (a n i)‖^2) ≤ δ) →
      ∃ U ∈ R, ‖U‖ ≤ 1 ∧ radFreqMass (c/4) t ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  classical
  intro R
  have ht' : 0 ≤ t := by linarith only [ht]
  obtain ⟨δ,hd,hd',h₁,h₂⟩ := radFreq_budget hc
    (show 0 < (c/4)*ε^2/32 by positivity) ht' M
  refine ⟨δ,hd,?_⟩
  intro α I _ a ha Y hYR hY hW hmass r hr hr' he
  obtain ⟨K,hK,u,w,h₃,h₄,h₅⟩ := radFreq_center_mix hW hmass he hd
  let b := radMix a u w
  have hb : ∀ i, b i ∈ R := radMix_mem ha u w
  obtain ⟨p,hp⟩ := radSlice_exists (radWeight_star b) t
  have hpr : p ∈ R := hp.mem (radWeight_mem hb)
  obtain ⟨h₆,h₇⟩ := hp.near_commuting (radWeight_star b) hY
    (commutant_iff.mp hYR p hpr).symm ht hx hd hd' h₅
  obtain ⟨h₈,h₉⟩ := radFreq_reduce hm hj hb hp hpr hr hr' hd h₆ h₇ h₃ h₄ h₁ h₂
  exact radFreq_recover_exact (Set.isClosed_centralizer _) hm hj hx
    (show 0 < c/4 by positivity) hε (radCompress_mem hb hpr)
    (radCompress_col ht' hp) (radCompress_row ht' hp) h₈ h₉
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- The single-orbit case. Positive mass and a small frequency defect
are uniform over the orbit. The convex limit is tested on `x` alone. -/
theorem radFreq_orbit_recover
    (hm : ∀ a ∈ StarSubalgebra.centralizer ℂ S,
      j.mirror a ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ S))
    (hj : j.J x = x) (hx : ‖x‖ = 1) (hc : 0 < c)
    {t ε : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (M : ℝ) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type uα)
      (a : α → H →L[ℂ] H), (∀ n, a n ∈ R) →
      ∀ Y ∈ commutantAlgebra R, ‖Y‖ ≤ t/2 →
      Y x ∈ closure (convexHull ℝ (range (fun i => (star (a i)*a i + a i*star (a i)) x))) →
      (∀ n, c ≤ ‖a n x‖^2) → ∀ r : ℝ, 0 < r → r ≤ M →
      (∀ n, ‖a n x-r • j.J (star (a n) x)‖^2 ≤ δ) →
      ∃ U ∈ R, ‖U‖ ≤ 1 ∧ radFreqMass (c/4) t ≤ ‖U x‖^2 ∧ ‖radFreq j r x U‖ < ε := by
  intro R
  obtain ⟨δ,hd,h⟩ := radFreq_center_recover hm hj hx hc ht hε M
  refine ⟨δ,hd,?_⟩
  intro α a ha Y hYR hY hW hmass r hr hr' he
  refine h α Unit (fun n _ => a n) (fun n _ => ha n) Y hYR hY ?_ ?_ r hr hr' ?_
  · simpa only [radWeight,Fintype.sum_unique] using hW
  · simpa only [Fintype.sum_unique] using hmass
  · simpa only [Fintype.sum_unique] using
      (show ∀ n, ‖radFreq j r x (a n)‖^2 ≤ δ from he)
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {A C D : H →L[ℂ] H} {x : H} {j : ModConj H} {r : ℝ}

variable {u : H →L[ℂ] H}

theorem radFreq_transport (hu : u ∈ unitary (H →L[ℂ] H)) (hf : u x = x)
    (hj : ∀ v, j.J (u v) = u (j.J v)) (A : H →L[ℂ] H) (r : ℝ) :
    let T := u*A*star u
    ‖T x‖ = ‖A x‖ ∧ ‖radFreq j r x T‖ = ‖radFreq j r x A‖ ∧
      (star T*T+T*star T) x = u ((star A*A+A*star A) x) := by
  intro T
  have ht (v : H) : T (u v) = u (A v) := by
    rw [show T = _ from rfl,mul_apply_eq_comp,← mul_apply_eq_comp (star u),
      hu.1,one_apply_eq_self,mul_apply_eq_comp]
  have hs (v : H) : star T (u v) = u (star A v) := by
    unfold T
    rw [star_mul,star_mul,star_star,mul_apply_eq_comp,mul_apply_eq_comp,
      ← mul_apply_eq_comp (star u),hu.1,one_apply_eq_self]
  have ht' : T x = u (A x) := by simpa only [hf] using ht x
  have hs' : star T x = u (star A x) := by simpa only [hf] using hs x
  refine ⟨by rw [ht',unitary_preserves_norm hu],?_,?_⟩
  · have hv (v : H) : u (r • v) = r • u v := by
      rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
    rw [radFreq,ht',hs',hj,← hv,← map_sub,unitary_preserves_norm hu]
    rfl
  · rw [add_apply,mul_apply_eq_comp (star T) T,mul_apply_eq_comp T (star T),ht',hs',ht,hs,
      add_apply,mul_apply_eq_comp (star A) A,mul_apply_eq_comp A (star A),map_add]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- Recovery from a single element, using only the convex orbit of
the vector of its two squares. The orbit may stay in a smaller centralizer. -/
theorem StandardModular.radFreq_from_center {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    (d : StandardModular R x)
    (hfix : ∀ s, d.m.U s x = x)
    (hJ : ∀ s v, d.j.J (d.m.U s v) = d.m.U s (d.j.J v))
    (hB : StarSubalgebra.centralizer ℂ S ≤ R)
    (hx : ‖x‖ = 1) (hc : 0 < c)
    {t ε : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (M : ℝ) :
    let B := StarSubalgebra.centralizer ℂ S
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : H →L[ℂ] H,
      (∀ s, d.m.U s * a * star (d.m.U s) ∈ B) →
      ∀ Y ∈ commutantAlgebra B, ‖Y‖ ≤ t/2 →
      Y x ∈ closure (convexHull ℝ
        (range (fun s => d.m.U s ((star a*a+a*star a) x)))) →
      c ≤ ‖a x‖^2 → ∀ r : ℝ, 0 < r → r ≤ M →
      ‖a x-r • d.j.J (star a x)‖^2 ≤ δ →
      ∃ U ∈ B, ‖U‖ ≤ 1 ∧ radFreqMass (c/4) t ≤ ‖U x‖^2 ∧ ‖radFreq d.j r x U‖ < ε := by
  intro B
  have hm (b : H →L[ℂ] H) (hb : b ∈ B) : d.j.mirror b ∈ commutantAlgebra B :=
    commutant_iff.mpr fun _ ha => commutant_iff.mp (d.mirror_left b (hB hb)) _ (hB ha)
  obtain ⟨δ,hd,h⟩ := radFreq_orbit_recover hm d.fixed hx hc ht hε M
  refine ⟨δ,hd,?_⟩
  intro a ha Y hY hY' horb hmass r hr hr' he
  let A (s : ℝ) := d.m.U s * a * star (d.m.U s)
  have h₁ (s : ℝ) : ‖A s x‖ = ‖a x‖ :=
    (radFreq_transport (d.m.unitary s) (hfix s) (hJ s) a r).1
  have h₂ (s : ℝ) : ‖radFreq d.j r x (A s)‖ = ‖radFreq d.j r x a‖ :=
    (radFreq_transport (d.m.unitary s) (hfix s) (hJ s) a r).2.1
  have h₃ (s : ℝ) :
      (star (A s)*A s + A s*star (A s)) x = d.m.U s ((star a*a+a*star a) x) :=
    (radFreq_transport (d.m.unitary s) (hfix s) (hJ s) a r).2.2
  refine h ℝ A ha Y hY hY' ?_ ?_ r hr hr' ?_
  · simpa only [h₃] using horb
  · intro s
    rwa [h₁]
  · intro s
    change ‖radFreq d.j r x (A s)‖^2 ≤ δ
    rw [h₂]
    exact he
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped RealSpace

variable {α : Type*} [Nonempty α] {U : α → H →L[ℂ] H}

theorem radFreq_orbit_min (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H))
    (hm : ∀ i j, ∃ k, U i * U j = U k) (x : H) :
    ∃ y ∈ closure (convexHull ℝ (range (fun i => U i x))), ∀ i, U i y = y := by
  let W := range (fun i => U i x)
  let K := convexHull ℝ W
  have hc : Convex ℝ K := convex_convexHull ℝ W
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have hn : (closure K).Nonempty :=
    ⟨U i₀ x,subset_closure (subset_convexHull ℝ W (mem_range_self i₀))⟩
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn
    isClosed_closure.isComplete hc.closure 0
  refine ⟨y,hy,?_⟩
  intro i
  have hs : MapsTo (U i) K K := by
    change K ⊆ (U i) ⁻¹' K
    apply convexHull_min _ (hc.linear_preimage ((U i).restrictScalars ℝ).toLinearMap)
    rintro _ ⟨j,rfl⟩
    apply subset_convexHull ℝ W
    obtain ⟨k,hk⟩ := hm i j
    exact ⟨k,DFunLike.congr_fun hk.symm x⟩
  have hm' := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hy).mp hmin _
    (hs.closure (U i).continuous hy)
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hm'
  have he := norm_sub_sq_real y (U i y)
  rw [unitary_preserves_norm (hU i)] at he
  exact Eq.symm (sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith only [he,hm',norm_nonneg (y-U i y)] : ‖y-U i y‖ = 0)))

theorem radFreq_orbit_projection (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H))
    (hm : ∀ i j, ∃ k, U i * U j = U k) {x v : H}
    (hv : ∀ i, U i v = v)
    (he : ∀ w : H, (∀ i, U i w = w) → ⟪w,x⟫_ℂ = ⟪w,v⟫_ℂ) :
    v ∈ closure (convexHull ℝ (range (fun i => U i x))) := by
  obtain ⟨y,hy,hy'⟩ := radFreq_orbit_min hU hm x
  let w := y-v
  have hw (i : α) : U i w = w := by rw [show w = _ from rfl,map_sub,hy',hv]
  let f := (innerSL ℂ w).restrictScalars ℝ
  have hf : y ∈ f ⁻¹' {⟪w,v⟫_ℂ} := by
    apply closure_minimal _ (isClosed_singleton.preimage f.continuous) hy
    apply convexHull_min _ ((convex_singleton _).linear_preimage f.toLinearMap)
    rintro _ ⟨i,rfl⟩
    change ⟪w,U i x⟫_ℂ = ⟪w,v⟫_ℂ
    calc
      _ = ⟪U i w,U i x⟫_ℂ := by rw [hw]
      _ = _ := by rw [unitary_inner (hU i),he w hw]
  have h₁ : ⟪w,w⟫_ℂ = 0 := by
    change ⟪w,y-v⟫_ℂ = 0
    rw [inner_sub_right,show ⟪w,y⟫_ℂ = ⟪w,v⟫_ℂ from hf,sub_self]
  have h₂ : y = v := sub_eq_zero.mp (inner_self_eq_zero.mp h₁)
  rwa [← h₂]
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

universe uI uα

variable {x : H} {j : ModConj H} {S : Set (H →L[ℂ] H)} {c : ℝ}

/-- The orbit criterion with the convex-hull condition expressed as
orthogonal projection to the invariant vectors. -/
theorem StandardModular.radFreq_from_projection {R : StarSubalgebra ℂ (H →L[ℂ] H)}
    (d : StandardModular R x)
    (hfix : ∀ s, d.m.U s x = x)
    (hJ : ∀ s v, d.j.J (d.m.U s v) = d.m.U s (d.j.J v))
    (hmul : ∀ i k, ∃ l, d.m.U i * d.m.U k = d.m.U l)
    (hB : StarSubalgebra.centralizer ℂ S ≤ R)
    (hx : ‖x‖ = 1) (hc : 0 < c)
    {t r : ℝ} (ht : 2 ≤ t) (hr : 0 < r) :
    let B := StarSubalgebra.centralizer ℂ S
    (∀ δ : ℝ, 0 < δ → ∃ a : H →L[ℂ] H,
      (∀ s, d.m.U s * a * star (d.m.U s) ∈ B) ∧
      c ≤ ‖a x‖^2 ∧ ‖a x-r • d.j.J (star a x)‖^2 ≤ δ ∧
      ∃ Y ∈ commutantAlgebra B, ‖Y‖ ≤ t/2 ∧ (∀ s, d.m.U s (Y x) = Y x) ∧
        ∀ w, (∀ s, d.m.U s w = w) →
          ⟪w,(star a*a+a*star a) x⟫_ℂ = ⟪w,Y x⟫_ℂ) →
    RadFreqSequence B d.j x r (radFreqMass (c/4) t) := by
  intro B h
  apply radFreq_choose
  intro ε hε
  obtain ⟨δ,hd,hrec⟩ := d.radFreq_from_center hfix hJ hB hx hc ht hε r
  obtain ⟨a,ha,hmass,he,Y,hY,hY',hv,hw⟩ := h δ hd
  exact hrec a ha Y hY hY' (radFreq_orbit_projection d.m.unitary hmul hv hw)
    hmass r hr le_rfl he
end PureSW
end
