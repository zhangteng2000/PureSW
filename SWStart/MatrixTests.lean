import SWStart.Graph
import SWStart.Irreducible

/-! Step 3 of Proposition 4.2. Use countably many dense pairs of vectors as tests for normal functionals. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H X : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace X]

def matrixTest (e x y : H) (T : H →L[ℂ] H) : ℂ :=
  ⟪y,T x⟫_ℂ - ⟪e,T e⟫_ℂ * ⟪y,x⟫_ℂ

theorem matrixTest_continuous (e x y : H) :
    Continuous (fun k : weakBall H => matrixTest e x y (ballOp k)) := by
  have hc (u v : H) : Continuous (fun k : weakBall H => ⟪v,ballOp k u⟫_ℂ) := by
    simpa only [Complex.star_def,inner_conj_symm] using (ballOp_continuous u v).star
  exact (hc x y).sub ((hc e e).mul continuous_const)

omit [CompleteSpace H] in
/-- Vanishing of the matrix coefficient tests for all vectors forces the operator to be scalar. -/
theorem scalar_of_dense_tests [SeparableSpace H] (e : H) (T : H →L[ℂ] H)
    (ht : ∀ i j, matrixTest e (denseSeq H i) (denseSeq H j) T = 0) :
    ∃ c : ℂ, T = c • 1 := by
  have h (x y : H) : matrixTest e x y T = 0 := by
    have hc : Continuous (fun p : H × H => matrixTest e p.1 p.2 T) :=
      (continuous_snd.inner (T.continuous.comp continuous_fst)).sub
        (continuous_const.mul (continuous_snd.inner continuous_fst))
    exact ((denseRange_denseSeq H).prodMap (denseRange_denseSeq H)).induction_on
      (p := fun p => matrixTest e p.1 p.2 T = 0) (x,y)
      (isClosed_eq hc continuous_const) (fun p => ht p.1 p.2)
  refine ⟨⟪e,T e⟫_ℂ,ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_⟩
  rw [smul_apply,one_apply_eq_self,inner_smul_right]
  exact sub_eq_zero.mp (h x y)

/-- The density condition in Step 2 of Proposition 4.2. -/
def DenseTests (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) : Prop :=
  ∀ x y : H, ∀ ε : ℝ, 0 < ε → Dense (smallCommutant σ (matrixTest e x y) ε)

theorem scalar_point [SeparableSpace H] [Nonempty X] [BaireSpace X]
    (σ : X → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H)
    (hc : ∀ a x, Continuous (fun z => σ z a x)) (hd : DenseTests σ e) :
    ∃ z : X, ScalarCommutant (σ z) univ := by
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hr (n : ℕ) : 0 < r n :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  let F (p : ℕ × ℕ × ℕ) :=
    smallCommutant σ (matrixTest e (denseSeq H p.1) (denseSeq H p.2.1)) (r p.2.2)
  have ho (p) : IsOpen (F p) := smallCommutant_open σ hc _ (matrixTest_continuous _ _ _) _
  have hD (p) : Dense (F p) := hd _ _ _ (hr _)
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen ho hD).nonempty
  have hb (T : H →L[ℂ] H) (hn : ‖T‖ ≤ 1) (hcom : ∀ a, Commute T (σ z a)) :
      ∃ c : ℂ, T = c • 1 := by
    apply scalar_of_dense_tests e
    intro i j
    by_contra hne
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    have hh := (mem_iInter.mp hz (i,j,n)) T hn hcom
    exact (not_lt_of_ge hn'.le) hh
  refine ⟨z,fun T ht => ?_⟩
  by_cases h0 : T = 0
  · exact ⟨0,by rw [h0,zero_smul]⟩
  let c : ℂ := (‖T‖ : ℂ)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))
  have htc (a : A) : Commute (c • T) (σ z a) := by
    show (c • T) * σ z a = σ z a * (c • T)
    rw [smul_mul_assoc,mul_smul_comm,(ht a (mem_univ a)).eq]
  have hn : ‖c • T‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℂ) h0).le
  obtain ⟨d,hd'⟩ := hb _ hn htc
  exact ⟨c⁻¹ * d,by rw [← smul_smul,← hd',inv_smul_smul₀ hc0]⟩

end PureSW
end
