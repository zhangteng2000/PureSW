import SWStart.Dilate

/-! A fixed pure shift in the commutant gives strong approximations to finite decompositions
    in which every new projection is equivalent to the identity. -/
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ} {P : Fin m → H →L[ℂ] H}

theorem cut_contract (hp : Partition P) (i : Fin m) (x : H) : ‖P i x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← partition_energy hp x]
  exact Finset.single_le_sum (f := fun i => ‖P i x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem pad_tendsto {Q : ℕ → Fin m → H →L[ℂ] H} (hq : ∀ n, Partition (Q n))
    {u : ℕ → H →L[ℂ] H} (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 x))
    (he : ∀ n i, Q n i*u n = u n*P i) (i : Fin m) (x : H) :
    Tendsto (fun n => Q n i x) atTop (𝓝 (P i x)) := by
  have ht : Tendsto (fun n => ‖x-u n x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x := x)).sub (hu x)).norm
  have hr : Tendsto (fun n => Q n i (x-u n x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => cut_contract (hq n) i _) ht
  have h := hr.add (hu (P i x))
  rw [zero_add] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have hh : Q n i (u n x) = u n (P i x) := DFunLike.congr_fun (he n i) x
  change Q n i (x-u n x) + u n (P i x) = Q n i x
  rw [map_sub,hh,sub_add_cancel]

variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (ρ : Rep A H)

theorem approx_full (hm : ShiftModel ρ) (hp : Partition P)
    (hc : ∀ i, ∀ b ∈ B, Commute (P i) (ρ b)) :
    ∃ Q : ℕ → Fin m → H →L[ℂ] H, (∀ n, Partition (Q n)) ∧
      (∀ n, FullPartition B ρ (range (Q n))) ∧
      ∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (P i x)) := by
  by_cases hz : m = 0
  · subst m
    have h01 : (0:H →L[ℂ] H) = 1 := by simpa using hp.total
    refine ⟨fun _ => P,fun _ => hp,?_,fun i => Fin.elim0 i⟩
    intro n
    exact ⟨0,P,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simpa using h01⟩,
      fun i => Fin.elim0 i,by rintro _ ⟨i,_⟩; exact Fin.elim0 i⟩
  obtain ⟨u,w,h,ht,hu,hw⟩ := hm.pair
  obtain ⟨v,hv,hc'⟩ := split_infinite ρ h hu hw m hz
  have hcomm (n : ℕ) (a : A) : Commute (widen (w^n) u) (ρ a) := by
    have hs : Commute (w^n) (ρ a) := (hw a).pow_left n
    have ha : Commute (star (w^n)) (ρ a) := by
      have he := congrArg star ((hw (star a)).pow_left n).eq
      rw [star_mul,star_mul,← map_star,star_star] at he
      exact he.symm
    exact ((Commute.one_left _).sub_left (hs.mul_left ha)).add_left ((hs.mul_left (hu a)).mul_left ha)
  choose Q hQ hf he using fun n => pad_full B ρ (split_widen h (iso_power h.right n)) hp hc
    (hcomm n) (fun a => ((hw a).pow_left n).mul_left (hw a)) hv hc'
  exact ⟨Q,hQ,hf,pad_tendsto hQ (widen_tendsto h ht) he⟩

end PureSW
end