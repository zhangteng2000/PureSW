import SWStart.Flatness

/-! Quadratic form identities for finite orthogonal decompositions. -/
noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ} {P : Fin m → H →L[ℂ] H}

structure Partition (P : Fin m → H →L[ℂ] H) : Prop where
  self : ∀ i, star (P i) = P i
  square : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

theorem range_partition {v : Fin m → H →L[ℂ] H} (h : IsoPartition v) :
    Partition (fun i => v i*star (v i)) := by
  refine ⟨fun _ => by rw [star_mul,star_star],fun i => ?_,fun i j hij => ?_,h.total⟩
  · rw [mul_assoc,← mul_assoc (star (v i)),h.iso,one_mul]
  · rw [mul_assoc,← mul_assoc (star (v i)),h.orth i j hij,zero_mul,mul_zero]

theorem partition_sum_apply (h : Partition P) (x : H) : ∑ i, P i x = x := by
  have he := DFunLike.congr_fun h.total x
  simpa only [sum_apply,one_apply_eq_self] using he

theorem partition_form (h : Partition P) (T : H →L[ℂ] H)
    (ht : ∀ i, Commute (P i) T) (x : H) :
    ∑ i, ⟪P i x,T (P i x)⟫_ℂ = ⟪x,T x⟫_ℂ := by
  have he (i : Fin m) : (P i).adjoint (T (P i x)) = P i (T x) := by
    have hi : star (P i) * T * P i = P i * T := by
      rw [h.self,mul_assoc,← (ht i).eq,← mul_assoc,h.square]
    exact DFunLike.congr_fun hi x
  simp_rw [← ContinuousLinearMap.adjoint_inner_right,he]
  rw [← inner_sum,partition_sum_apply h]

theorem partition_energy (h : Partition P) (x : H) :
    ∑ i, ‖P i x‖^2 = ‖x‖^2 := by
  have he := congrArg Complex.re (partition_form h 1 (fun _ => Commute.one_right _) x)
  have hi (y : H) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa only [one_apply_eq_self,Complex.re_sum,hi] using he

end PureSW
end