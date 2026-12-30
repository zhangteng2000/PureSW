import SWStart.Remaining
import SWStart.Diameter

/-! Concrete vector functionals and norm continuity in Section 3. -/
noncomputable section
open Set TopologicalSpace Metric Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

def repCoefficient (π : Rep A H) (x y : H) : A →L[ℂ] ℂ where
  toFun a := ⟪x,π a y⟫_ℂ
  map_add' a b := by rw [map_add,add_apply,inner_add_right]
  map_smul' c a := by rw [map_smul,smul_apply,inner_smul_right]; rfl
  cont := by
    let L := π.toAlgHom.toLinearMap.mkContinuous 1 (fun a => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le π a)
    exact (show Continuous (fun _ : A => x) from continuous_const).inner
      (L.continuous.clm_apply (show Continuous (fun _ : A => y) from continuous_const))

theorem repCoefficient_bound (π : Rep A H) (x y : H) : ‖repCoefficient π x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖⟪x,π a y⟫_ℂ‖ ≤ _
  rw [mul_assoc,mul_comm ‖y‖]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left ((π a).le_opNorm y |>.trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg _)))
      (norm_nonneg _))

theorem coefficient_cont (π : Rep A H) :
    Continuous (fun xy : H × H => repCoefficient π xy.1 xy.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have ht : Tendsto (fun q : H × H => ‖q.1-p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2-p.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : H × H => ‖q.1-p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2-p.2‖) :=
      (((continuous_fst.sub continuous_const).norm).mul continuous_snd.norm).add
        (continuous_const.mul (continuous_snd.sub continuous_const).norm)
    simpa using hc.tendsto p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro q
  have he : repCoefficient π q.1 q.2 - repCoefficient π p.1 p.2 =
      repCoefficient π (q.1-p.1) q.2 + repCoefficient π p.1 (q.2-p.2) := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪q.1,π a q.2⟫_ℂ - ⟪p.1,π a p.2⟫_ℂ =
      ⟪q.1-p.1,π a q.2⟫_ℂ + ⟪p.1,π a (q.2-p.2)⟫_ℂ
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (repCoefficient_bound ..) (repCoefficient_bound ..))

def vectorSet (B : StarSubalgebra ℂ A) (σ : Rep A H) : Set (A →L[ℂ] ℂ) :=
  {f | ∃ π : Rep A H, ExtendsOn B σ π ∧ ∃ x : H, f = vectorFunctional π x}

/-- Norm separability of the set of vector functionals gives a common point of continuity for all vectors. -/
def NormPoint (B : StarSubalgebra ℂ A) (σ : Rep A H) : Prop :=
  ∃ z : Xset B σ, ∀ x, ContinuousAt (fun w => vectorFunctional (extRep B σ w) x) z

theorem dual_dist_iff (f g : A →L[ℂ] ℂ) {r : ℝ} (hr : 0 < r) :
    dist f g ≤ r ↔ ∀ a, ‖f a-g a‖ ≤ r * ‖a‖ := by
  rw [dist_eq_norm]
  exact ⟨fun h a => ((f-g).le_opNorm a).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h => ContinuousLinearMap.opNorm_le_bound _ hr.le h⟩

set_option maxHeartbeats 650000 in
theorem point_of_separable [SeparableSpace A] [SeparableSpace H] (B : StarSubalgebra ℂ A)
    (σ : Rep A H) (hs : IsSeparable (vectorSet B σ)) : NormPoint B σ := by
  let S := vectorSet B σ
  let _ : SeparableSpace S := hs.separableSpace
  let _ : BaireSpace (Xset B σ) := Xset_baire B σ
  let _ : Nonempty (Xset B σ) := Xset_nonempty B σ
  let f (x : H) (z : Xset B σ) : S := ⟨vectorFunctional (extRep B σ z) x,
    extRep B σ z,extRep_fix B σ z,x,rfl⟩
  let _ : Nonempty S := ⟨f 0 (Classical.arbitrary _)⟩
  have hf (x : H) (y : S) (r : ℝ) (hr : 0 < r) :
      IsClosed (f x ⁻¹' closedBall y r) := by
    have he : f x ⁻¹' closedBall y r =
        ⋂ a : A, {z : Xset B σ | ‖⟪x,extRep B σ z a x⟫_ℂ - y.val a‖ ≤ r * ‖a‖} := by
      ext z
      rw [mem_preimage,mem_closedBall,Subtype.dist_eq,mem_iInter]
      exact dual_dist_iff (f x z).val y.val hr
    rw [he]
    exact isClosed_iInter fun a => isClosed_le
      (((continuous_const.inner (extRep_cont B σ a x)).sub continuous_const).norm) continuous_const
  have hb (v w : H) (z : Xset B σ) : dist (f v z) (f w z) ≤ (‖v‖ + ‖w‖) * ‖v-w‖ := by
    rw [Subtype.dist_eq,dist_eq_norm]
    exact vector_perturbation (extRep B σ z) (NonUnitalStarAlgHom.norm_apply_le _) v w
      _ _ (fun _ => rfl) (fun _ => rfl)
  obtain ⟨z,hz⟩ := common_vector_continuity f hf hb
  exact ⟨z,fun x => continuous_subtype_val.continuousAt.comp (hz x)⟩

end PureSW
end