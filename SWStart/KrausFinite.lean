import SWStart.KrausDual
import SWStart.PairedGeneration

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
open scoped RealSpace ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)} {M : StarSubalgebra ℂ (K →L[ℂ] K)}
  {x y : H} {X : K} {a b : H →L[ℂ] H}
/-- Two inclusions for modular conjugation give the bicommutant equality. -/
theorem StandardModular.kr_centralizer (d : StandardModular R x) :
    ∃ S, R=StarSubalgebra.centralizer ℂ S := by
  refine ⟨(commutantAlgebra R : Set (H →L[ℂ] H)),?_⟩
  change R=commutantAlgebra (commutantAlgebra R)
  apply le_antisymm
  · intro a ha
    exact commutant_iff.mpr (fun b hb => (commutant_iff.mp hb _ ha).symm)
  · intro a ha
    exact kr_mem_of_commute d (commutant_iff.mp ha)

theorem StandardModular.kr_generates (d : StandardModular R x) (a : H →L[ℂ] H)
    (_ha : a ∈ R) (h : ∀ b ∈ R, ∀ c ∈ R, d.j.J (b x)=c x → Commute a b) :
    ∀ b ∈ R, Commute a b := by
  obtain ⟨S,hS⟩ := d.kr_centralizer
  subst R
  exact fun _ hb => d.pair_generates h hb

variable {ι : Type*} [Fintype ι]

/-- One finite Kraus average approximates the projections of finitely many vectors Tᵢ x onto the closed orbit of the center. Swapping coordinates pairs the column indices. -/
theorem StandardModular.kraus_grid (d : StandardModular R x)
    (T : ι → H →L[ℂ] H) (hT : ∀ i, T i ∈ R) {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (v : Fin n × Fin n → H →L[ℂ] H), (∀ i, v i ∈ R) ∧
      (∑ i,star (v i)*v i)=1 ∧ (∀ i, d.j.J (v i x)=v i.swap x) ∧
      (∀ a ∈ R, ⟪x,krAverage v a x⟫_ℂ=⟪x,a x⟫_ℂ) ∧
      ∀ i, dist (krAverage v (T i) x) (krCenterProj R x (T i x))<ε := by
  obtain ⟨Φ,hΦ,he⟩ := krOrbit_finite (fun _ _ _ _ => az_recovery) d d.kr_generates
    T hT Finset.univ hε
  obtain ⟨n,v,hv,hu,hp,hi,hc⟩ := kr_mean_pair d hΦ
  exact ⟨n,v,hv,hu,hp,hi,fun i => (hc _ (hT i) _
    ((krCenterSpace R x).starProjection_apply_mem _)).trans_lt (he i (Finset.mem_univ _))⟩

theorem StandardModular.kraus_finite (d : StandardModular R x)
    (T : ι → H →L[ℂ] H) (hT : ∀ i, T i ∈ R) {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (v : Fin n → H →L[ℂ] H) (τ : Fin n → Fin n), (∀ i, v i ∈ R) ∧
      (∑ i,star (v i)*v i)=1 ∧ Function.Involutive τ ∧ (∀ i, d.j.J (v i x)=v (τ i) x) ∧
      (∀ a ∈ R, ⟪x,krAverage v a x⟫_ℂ=⟪x,a x⟫_ℂ) ∧
      ∀ i, dist (krAverage v (T i) x) (krCenterProj R x (T i x))<ε := by
  classical
  obtain ⟨n,v,hv,hu,hp,hi,hc⟩ := d.kraus_grid T hT hε
  let e := (Fintype.equivFin (Fin n × Fin n)).symm
  let w (i) := v (e i)
  let τ (i) := e.symm (e i).swap
  have he (a) : krAverage w a=krAverage v a := Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨_,w,τ,fun i => hv _,?_,?_,?_,?_,?_⟩
  · exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hu
  · intro i
    simp [τ]
  · intro i
    simpa only [w,τ,Equiv.apply_symm_apply] using hp (e i)
  · intro a ha
    rw [he,hi a ha]
  · intro i
    rw [he]
    exact hc i

end PureSW
end
