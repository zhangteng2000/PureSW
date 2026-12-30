import SWStart.PairedGeneration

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

variable {u : H →L[ℂ] H}

theorem opposite_conjugation (hu : u ∈ unitary (H →L[ℂ] H))
    (h : ∀ a ∈ R, star u*a*u ∈ R) (hb : b ∈ commutantAlgebra R) :
    u*b*star u ∈ commutantAlgebra R := by
  apply commutant_iff.mpr
  intro a ha
  have e := congrArg (fun v => u*v*star u) (commutant_iff.mp hb _ (h a ha)).eq
  simp only [mul_assoc,hu.2,mul_one,one_mul] at e
  change u*b*star u*a = a*(u*b*star u)
  have h' : u*(star u*(a*(u*(b*star u)))) = a*(u*(b*star u)) := by
    rw [← mul_assoc,hu.2,one_mul]
  simp only [mul_assoc]
  exact e.trans h'

theorem conjugate_paired (hu : u ∈ unitary (H →L[ℂ] H))
    (h : ∀ a ∈ R, u*a*star u ∈ R) (h' : ∀ a ∈ R, star u*a*u ∈ R)
    {w} (hw : w ∈ PairedActions R) : u*w*star u ∈ PairedActions R := by
  obtain ⟨a,ha,ha',b,hb,hb',rfl⟩ := hw
  have hs := star_unitary_mem hu
  refine ⟨_,h _ ha,mul_mem (mul_mem hu ha') hs,_,opposite_conjugation hu h' hb,
    mul_mem (mul_mem hu hb') hs,?_⟩
  simp only [mul_assoc]
  rw [← mul_assoc (star u),hu.1,one_mul]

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

variable {u : H →L[ℂ] H}

theorem StableVec.transport (hz : StableVec (PairedActions R) x z)
    (hu : u ∈ unitary (H →L[ℂ] H)) (hf : u x = x)
    (hw : ∀ w ∈ PairedActions R, star u*w*u ∈ PairedActions R) :
    StableVec (PairedActions R) x (u z) := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hz ε hε
  refine ⟨δ,hδ,?_⟩
  intro w hh ht
  have h (v : H) : dist ((star u*w*u) v) v = dist (w (u v)) (u v) := by
    rw [dist_eq_norm,← unitary_preserves_norm hu, map_sub,← mul_apply_eq_comp u,
      ← mul_assoc u,← mul_assoc u,hu.2,one_mul,mul_apply_eq_comp,dist_eq_norm]
  rw [← h]
  apply he _ (hw _ hh)
  rw [h,hf]
  exact ht

theorem StandardModular.paired (d : StandardModular R x) (s : ℝ) {w}
    (hw : w ∈ PairedActions R) :
    d.m.U s*w*star (d.m.U s) ∈ PairedActions R := by
  apply conjugate_paired (d.m.unitary s) (d.stable s) _ hw
  intro a ha
  have h := d.stable (-s) a ha
  rwa [← d.m.star_U s,star_star] at h

theorem StandardModular.transport (d : StandardModular R x)
    (hz : StableVec (PairedActions R) x z) (s : ℝ) :
    StableVec (PairedActions R) x (d.m.U s z) := by
  apply hz.transport (d.m.unitary s) (d.U_fixed s)
  intro w hw
  have h := d.paired (-s) hw
  rwa [← d.m.star_U s,star_star] at h

theorem StandardModular.stable_conjugate (d : StandardModular R x)
    (s : ℝ) (a) (ha : a ∈ stableAlgebra R x) :
    d.m.U s*a*star (d.m.U s) ∈ stableAlgebra R x := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := (stableAlgebra_iff d.codense).mp ha
  apply (stableAlgebra_iff d.codense).mpr
  refine ⟨d.stable _ _ ha₁,?_,?_⟩
  · rw [mul_apply_eq_comp,d.m.star_U,d.U_fixed,mul_apply_eq_comp]
    exact d.transport ha₂ _
  · rw [star_mul,star_star,star_mul,← mul_assoc,mul_apply_eq_comp,d.m.star_U,d.U_fixed,
      mul_apply_eq_comp]
    exact d.transport ha₃ _

end PureSW
end
