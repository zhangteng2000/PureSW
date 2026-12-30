import SWStart.OrbitDensity

/-! Countable amplification. Weak operator compactification assembles a sequence of isometries without rearranging infinite operator series.
    First construct a representation satisfying the intertwining relations in all columns, then prove density for the amplification. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Choose coordinate embeddings in the product model. Each finite initial segment extends to a finite decomposition by isometries.
    Distinct coordinates have orthogonal ranges, and the restrictions to all coordinates determine the operator uniquely. -/
structure Frame (B : StarSubalgebra ℂ A) (ρ : Rep A H) (v : ℕ → H →L[ℂ] H) : Prop where
  complete : ∀ n : ℕ, ∃ (m : ℕ) (u : Fin m → (H →L[ℂ] H)), IsoPartition u ∧
    (∀ i, ∀ b ∈ B, Commute (u i) (ρ b)) ∧ (∀ j ≤ n, ∃ i, u i = v j)
  orth : ∀ i j, i ≠ j → star (v i) * v j = 0
  total : ∀ S T : H →L[ℂ] H, (∀ i, S * v i = T * v i) → S = T

variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

def ampSlice (v : ℕ → H →L[ℂ] H) (π : Rep A H) (n : ℕ) : Set (Envelope B ρ) :=
  {p | ∀ i ≤ n, ∀ a, observe B ρ p a * v i = v i * π a}

theorem ampSlice_closed (v : ℕ → H →L[ℂ] H) (π : Rep A H) (n : ℕ) :
    IsClosed (ampSlice B ρ v π n) := by
  have he : ampSlice B ρ v π n = {p : Envelope B ρ | ∀ i : Fin (n+1), ∀ a : A, ∀ x y : H,
      ⟪y,observe B ρ p a (v i x)⟫_ℂ = ⟪y,v i (π a x)⟫_ℂ} := by
    ext p
    constructor
    · intro hp i a x y
      exact congrArg (fun z => ⟪y,z⟫_ℂ)
        (DFunLike.congr_fun (hp i (Nat.le_of_lt_succ i.isLt) a) x)
    · intro hp i hi a
      apply ContinuousLinearMap.ext
      intro x
      exact ext_inner_left ℂ (fun y => hp ⟨i,Nat.lt_succ_of_le hi⟩ a x y)
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun a =>
    isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (observe_cont B ρ a (v i x) y) continuous_const

theorem amplify_rep {v : ℕ → H →L[ℂ] H} (hv : Frame B ρ v)
    (π : Rep A H) (hπ : ExtendsOn B ρ π) :
    ∃ σ : Rep A H, ExtendsOn B ρ σ ∧ ∀ i a, σ a * v i = v i * π a := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  let K := ampSlice B ρ v π
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨m,u,hu,hc,he⟩ := hv.complete n
    let τ := sumRep hu (fun _ => π)
    have ht : ExtendsOn B ρ τ := fun b hb => sumRep_fixed hu (fun _ => π) b _
      (fun _ => hπ b hb) (fun i => hc i b hb)
    obtain ⟨z,hz⟩ := extRep_surjective B ρ τ ht
    refine ⟨z.val,?_⟩
    intro j hj a
    obtain ⟨i,hi⟩ := he j hj
    rw [← hi,← extRep_eq,hz]
    exact diagonalSum_right hu (fun _ => π a) i
  have hcl := ampSlice_closed B ρ v π
  have hdec (n : ℕ) : K (n+1) ⊆ K n := fun _ hp i hi => hp i (Nat.le_succ_of_le hi)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hdec hne (hcl 0).isCompact hcl
  have he (i : ℕ) (a : A) : observe B ρ p a * v i = v i * π a :=
    (mem_iInter.mp hp i) i le_rfl a
  have hm (a b : A) : observe B ρ p (a*b) = observe B ρ p a * observe B ρ p b := by
    apply hv.total
    intro i
    rw [he,map_mul,mul_assoc (observe B ρ p a),he,← mul_assoc (observe B ρ p a),he,mul_assoc]
  let σ : Rep A H :=
    { toFun := observe B ρ p
      map_zero' := by rw [observe_restrict B ρ p 0 B.zero_mem,map_zero]
      map_one' := by rw [observe_restrict B ρ p 1 B.one_mem,map_one]
      map_add' := observe_add B ρ p
      map_mul' := hm
      commutes' := by
        intro r
        rw [observe_restrict B ρ p _ (B.algebraMap_mem r)]
        exact ρ.commutes r
      map_star' := observe_star B ρ p }
  exact ⟨σ,observe_restrict B ρ p,he⟩

theorem extRep_tendsto {z : ℕ → Xset B ρ} {w : Xset B ρ}
    (hs : ∀ a x, Tendsto (fun n => extRep B ρ (z n) a x) atTop (𝓝 (extRep B ρ w a x))) :
    Tendsto z atTop (𝓝 w) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  let c : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he (t : Xset B ρ) : (t.val.val a).val p =
      (star c)⁻¹ * ⟪extRep B ρ t a p.1,p.2⟫_ℂ := by
    rw [extRep_eq]
    change _ = (star c)⁻¹ * ⟪c • ballOp (t.val.val a) p.1,p.2⟫_ℂ
    rw [inner_smul_left,ballOp_inner]
    change _ = (star c)⁻¹ * (star c * _)
    rw [inv_mul_cancel_left₀ (star_ne_zero.mpr hc)]
  change Tendsto (fun n => ((z n).val.val a).val p) atTop (𝓝 ((w.val.val a).val p))
  simp_rw [he]
  exact ((hs a p.1).inner (tendsto_const_nhds (x := p.2)) (𝕜 := ℂ)).const_mul _

theorem intertwining_tendsto (π : Rep A H) (σ : ℕ → Rep A H)
    (u : ℕ → H →L[ℂ] H)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 x))
    (he : ∀ n a, σ n a * u n = u n * π a) (a : A) (x : H) :
    Tendsto (fun n => σ n a x) atTop (𝓝 (π a x)) := by
  have ht : Tendsto (fun n => ‖a‖ * ‖x-u n x‖) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := x)).sub (hu x)).norm.const_mul ‖a‖
    simpa only [sub_self,norm_zero,mul_zero] using h
  have hs : Tendsto (fun n => σ n a (x-u n x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro n
    exact ((σ n a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _))
  have h := hs.add (hu (π a x))
  rw [zero_add] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have hh : σ n a (u n x) = u n (π a x) := DFunLike.congr_fun (he n a) x
  change σ n a (x-u n x) + u n (π a x) = σ n a x
  rw [map_sub,hh,sub_add_cancel]

/-- Choose a sequence of coordinate systems whose first isometric embeddings converge strongly to the identity. -/
def MovingFrames : Prop :=
  ∃ v : ℕ → ℕ → H →L[ℂ] H, (∀ n, Frame B ρ (v n)) ∧
    ∀ x : H, Tendsto (fun n => v n 0 x) atTop (𝓝 x)

def Amplified (σ : Rep A H) : Prop :=
  ∃ (π : Rep A H) (v : ℕ → H →L[ℂ] H), ExtendsOn B ρ π ∧ Frame B ρ v ∧
    ∀ i a, σ a * v i = v i * π a

theorem dense_amplifications (hf : MovingFrames B ρ) :
    Dense {z : Xset B ρ | Amplified B ρ (extRep B ρ z)} := by
  obtain ⟨v,hv,ht⟩ := hf
  intro p
  let π := extRep B ρ p
  have hπ : ExtendsOn B ρ π := extRep_fix B ρ p
  choose σ he hs using fun n => amplify_rep B ρ (hv n) π hπ
  choose z hz using fun n => extRep_surjective B ρ (σ n) (he n)
  have hlim : Tendsto z atTop (𝓝 p) := by
    apply extRep_tendsto B ρ
    intro a x
    simp_rw [hz]
    exact intertwining_tendsto π σ (fun n => v n 0) ht (fun n => hs n 0) a x
  apply mem_closure_of_tendsto hlim
  filter_upwards with n
  rw [hz]
  exact ⟨π,v n,hπ,hv n,hs n⟩

theorem orbit_of_amplifications (hf : MovingFrames B ρ) (τ : Rep A H)
    (ht : ExtendsOn B ρ τ) (hi : InfiniteMultiplicity τ)
    (hlock : ∀ π : Rep A H, ExtendsOn B ρ π → Amplified B ρ π → Lockable B ρ π) :
    Dense {z : Xset B ρ | OrbitMember B ρ τ (extRep B ρ z)} :=
  orbit_dense B ρ τ ht hi ((dense_amplifications B ρ hf).mono
    (fun z hz => hlock _ (extRep_fix B ρ z) hz))

end PureSW
end