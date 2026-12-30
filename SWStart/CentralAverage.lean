import SWStart.StableFlow
import SWStart.FrequencyOrbit

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

def azAnnihilator (m : AzCalculus D F) (v : H) : Ideal C(AzInterval,ℂ) where
  carrier := {f | m.ev f v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change m.ev (f+g) v = 0
    rw [map_add,add_apply,show m.ev f v = 0 from hf,show m.ev g v = 0 from hg,add_zero]
  smul_mem' := by
    intro f g hg
    change m.ev (f*g) v = 0
    rw [map_mul,mul_apply_eq_comp,show m.ev g v = 0 from hg,map_zero]

theorem AzCalculus.kill (m : AzCalculus D F) (v : H) (f : C(AzInterval,ℂ))
    (h : ∀ t, f t ≠ 0 → ∃ g : C(AzInterval,ℂ), m.ev g v = 0 ∧ g t ≠ 0) :
    m.ev f v = 0 := by
  let I := azAnnihilator m v
  have hc : IsClosed (I : Set C(AzInterval,ℂ)) :=
    isClosed_eq (m.ev_cont.clm_apply continuous_const) continuous_const
  change f ∈ I
  rw [← ContinuousMap.idealOfSet_ofIdeal_isClosed hc,ContinuousMap.mem_idealOfSet]
  intro t ht
  by_contra hn
  obtain ⟨g,hg,he⟩ := h t hn
  exact ht (ContinuousMap.mem_setOfIdeal.mpr ⟨g,hg,he⟩)

theorem azPhase_separate (t : AzInterval) (h : (azRoot*azCoord) t ≠ 0) :
    ∃ s : ℝ, azPhase s t.val ≠ 1 := by
  have h₁ : -1 < t.val := lt_of_le_of_ne t.property.1 (by
    intro e
    apply h
    simp [azRoot,e.symm])
  have h₂ : t.val < 1 := lt_of_le_of_ne t.property.2 (by
    intro e
    apply h
    simp [azRoot,e])
  let z := Real.log (1+t.val)-Real.log (1-t.val)
  have hn : z ≠ 0 := by
    intro he
    have he' := Real.log_injOn_pos
      (show 0 < 1+t.val by linarith) (show 0 < 1-t.val by linarith) (sub_eq_zero.mp he)
    apply h
    simp [azCoord,show t.val = 0 by linarith]
  refine ⟨2 * Real.pi / z,?_⟩
  have e : azPhase (2 * Real.pi / z) t.val = -1 := by
    rw [azPhase,← Complex.exp_pi_mul_I]
    change Complex.exp (_*(z:ℂ)) = _
    congr 1
    push_cast
    have hne := Complex.ofReal_ne_zero.mpr hn
    field_simp
  rw [e]
  norm_num

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem StandardModular.F_injective (d : StandardModular R x) :
    Function.Injective d.F := by
  intro y v h
  have hi := plane_square_injective d.dense d.codense
  rw [← d.pair.defect] at hi
  apply hi
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h]

theorem StandardModular.fixed_iff (d : StandardModular R x) (v : H) :
    (∀ s : ℝ, d.m.U s v = v) ↔ saDefect R x v = 0 := by
  refine ⟨fun hv => ?_,fun h s => d.m.U_fixed h s⟩
  apply d.F_injective
  rw [map_zero]
  have e : d.m.ev (azRoot * azCoord) v = 0 := by
    apply d.m.kill
    intro t ht
    obtain ⟨s,hs⟩ := azPhase_separate t ht
    refine ⟨modCalc_wave s - azRoot,?_,?_⟩
    · have hc := (d.m.comm d.dense_F s azRoot).eq
      rw [d.m.root] at hc
      rw [map_sub,d.m.root,sub_apply,← d.m.UF,hc,mul_apply_eq_comp,hv,sub_self]
    · have hz : azRoot t ≠ 0 := left_ne_zero_of_mul ht
      change azPhase s t.val * azRoot t - azRoot t ≠ 0
      rw [← sub_one_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hs) hz
  rwa [map_mul,d.m.root,d.m.coord,mul_apply_eq_comp] at e

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

theorem StandardModular.center_iff
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x) :
    let B := stableAlgebra (StarSubalgebra.centralizer ℂ S) x
    (∀ t : ℝ, d.m.U t (a x) = a x) ↔ a ∈ commutantAlgebra B := by
  intro B
  rw [d.fixed_iff]
  refine ⟨fun h => commutant_iff.mpr fun _ hb => d.stable_commute hx ha.1 h hb,?_⟩
  intro h
  obtain ⟨u,hu,v,hv,hs,ht,rfl⟩ := sa_decompose (show a ∈ B ⊓ commutantAlgebra B from ⟨ha,h⟩)
  have hu' := (d.center_sa_iff hx hu.1 hs).mpr (commutant_iff.mp hu.2)
  have hv' := (d.center_sa_iff hx hv.1 ht).mpr (commutant_iff.mp hv.2)
  rw [add_apply,smul_apply,map_add,map_smul,hu',hv',smul_zero,add_zero]

theorem StandardModular.operator_iff (d : StandardModular R x) (ha : a ∈ R) :
    (∀ t : ℝ, d.m.U t (a x) = a x) ↔ (∀ t : ℝ, d.m.U t * a * star (d.m.U t) = a) := by
  have h (s : ℝ) : (d.m.U s * a * star (d.m.U s)) x = d.m.U s (a x) := by
    rw [mul_apply_eq_comp,d.m.star_U,d.U_fixed,mul_apply_eq_comp]
  constructor
  · intro he t
    exact d.codense.separate (d.stable _ _ ha) ha ((h t).trans (he t))
  · intro he t
    rw [← h,he]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

structure CentralAverage (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (a z : H →L[ℂ] H) : Prop where
  mem : z ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x
  comm : z ∈ commutantAlgebra (stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
  self : star z = z
  fix : ∀ i : ℝ, d.m.U i (z x) = z x
  test : ∀ w : H, (∀ s : ℝ, d.m.U s w = w) → ⟪w,a x⟫_ℂ = ⟪w,z x⟫_ℂ

theorem StandardModular.average_one
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hs : star a = a) (hn : ‖a‖ ≤ 1) :
    ∃ z, CentralAverage d a z ∧ ‖z‖ ≤ 1 := by
  let R := StarSubalgebra.centralizer ℂ S
  let B := stableAlgebra R x
  obtain ⟨y,hy,ht⟩ := radFreq_orbit_min d.m.unitary
    (fun i j => ⟨i+j,(d.m.U_add d.dense_F i j).symm⟩) (a x)
  have hm : y ∈ saBallAt B x := by
    have hc : IsClosed (saBallAt B x) := by
      unfold B R
      rw [stableAlgebra_centralizer]
      exact saBallAt_closed _ _
    apply closure_minimal _ hc hy
    apply convexHull_min _ (saBallAt_convex _ _)
    rintro _ ⟨i,rfl⟩
    refine ⟨_,d.stable_conjugate i a ha,?_,?_,?_⟩
    · rw [star_mul,star_star,star_mul,hs,← mul_assoc]
    · rw [CStarRing.norm_mul_mem_unitary _ (star_unitary_mem (d.m.unitary i)),
        CStarRing.norm_mem_unitary_mul _ (d.m.unitary i)]
      exact hn
    · rw [mul_apply_eq_comp,d.m.star_U,d.U_fixed,mul_apply_eq_comp]
  obtain ⟨z,hz,hz',hz'',rfl⟩ := hm
  refine ⟨z,⟨hz,(d.center_iff hx hz).mp ht,hz',ht,?_⟩,hz''⟩
  intro w hw
  let f := (innerSL ℂ w).restrictScalars ℝ
  have h : z x ∈ f ⁻¹' {⟪w,a x⟫_ℂ} := by
    apply closure_minimal _ (isClosed_singleton.preimage f.continuous) hy
    apply convexHull_min _ ((convex_singleton _).linear_preimage f.toLinearMap)
    rintro _ ⟨i,rfl⟩
    change ⟪w,d.m.U i (a x)⟫_ℂ = ⟪w,a x⟫_ℂ
    calc
      _ = ⟪d.m.U i w,d.m.U i (a x)⟫_ℂ := by rw [hw]
      _ = _ := unitary_inner (d.m.unitary i) _ _
  exact Eq.symm h

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

theorem CentralAverage.scale {z : H →L[ℂ] H} (h : CentralAverage d a z) (c : ℝ) :
    CentralAverage d ((c:ℂ) • a) ((c:ℂ) • z) := by
  refine ⟨(stableAlgebra _ _).smul_mem h.mem _,(commutantAlgebra _).smul_mem h.comm _,
    ?_,?_,?_⟩
  · rw [star_smul,h.self,Complex.star_def,Complex.conj_ofReal]
  · intro i
    rw [smul_apply,map_smul,h.fix]
  · intro w hw
    rw [smul_apply,smul_apply,inner_smul_right,inner_smul_right,h.test _ hw]

theorem StandardModular.average
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hs : star a = a) : ∃ z, CentralAverage d a z := by
  let c := ‖a‖+1
  have hc : 0 < c := by unfold c; positivity
  have hne : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hh : star ((c:ℂ)⁻¹ • a) = (c:ℂ)⁻¹ • a := by
    rw [star_smul,star_inv₀,hs,Complex.star_def,Complex.conj_ofReal]
  have hn : ‖(c:ℂ)⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,inv_mul_le_iff₀ hc]
    unfold c
    linarith
  obtain ⟨z,hz,_⟩ := d.average_one hx ((stableAlgebra _ _).smul_mem ha (c:ℂ)⁻¹) hh hn
  have h := hz.scale c
  rw [smul_inv_smul₀ hne] at h
  exact ⟨_,h⟩

end PureSW
end
