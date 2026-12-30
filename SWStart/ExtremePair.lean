import SWStart.ProbeCover
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Distinct states agreeing on a proper subalgebra. The quotient of A × A by the diagonal copy of B yields a norming functional
    without assuming pure-state separation or using bidual theory. -/
noncomputable section
open Set Metric TopologicalSpace
open scoped ComplexOrder ComplexStarModule
namespace PureSW
variable {A : Type*} [CStarAlgebra A]

theorem norm_two_sides [Nontrivial A] {a : A} (ha : IsSelfAdjoint a) :
    1 + ‖a‖ ≤ max ‖1+a‖ ‖-1+a‖ := by
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum a ha with h|h
  · have ht := spectrum.norm_le_norm_of_mem
      ((spectrum.add_mem_add_iff (s := (1:ℝ))).mpr h)
    rw [map_one,Real.norm_of_nonneg (by positivity),add_comm ‖a‖] at ht
    exact ht.trans (le_max_left _ _)
  · have ht := spectrum.norm_le_norm_of_mem
      ((spectrum.add_mem_add_iff (s := (-1:ℝ))).mpr h)
    rw [map_neg,map_one,← neg_add,norm_neg,Real.norm_of_nonneg (by positivity),add_comm ‖a‖] at ht
    exact ht.trans (le_max_right _ _)

theorem split_distance (B : StarSubalgebra ℂ A) [Nontrivial A]
    (a : A) (ha : IsSelfAdjoint a) :
    1 + infDist a (B : Set A) ≤ ‖(subspace (diagB B)).mkQ ((1,-1) + (a,a))‖ := by
  rw [quotient_norm_eq_infDist]
  apply (le_infDist (show (subspace (diagB B) : Set (A × A)).Nonempty from ⟨0,zero_mem _⟩)).mpr
  rintro _ ⟨b,hb,rfl⟩
  change b ∈ B at hb
  have hbs : star b ∈ B := star_mem hb
  let t : A := (ℜ b : A)
  have ht : t ∈ B := by
    dsimp [t]
    rw [realPart_apply_coe,← Complex.coe_smul]
    exact (subspace B).smul_mem _ (B.add_mem hb hbs)
  have ht' : IsSelfAdjoint t := (ℜ b).property
  have hreal (z : A) (hz : IsSelfAdjoint z) : (ℜ z : A) = z := by
    rw [realPart_apply_coe,hz.star_eq,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hr (x : A) (hx : IsSelfAdjoint x) : ‖x+(a-t)‖ ≤ ‖x+a-b‖ := by
    have he : (ℜ (x+a-b) : A) = x+(a-t) := by
      rw [map_sub,map_add,AddSubgroup.coe_sub,AddSubgroup.coe_add,hreal x hx,hreal a ha,add_sub_assoc]
    rw [← he]
    exact realPart.norm_le (x+a-b)
  apply le_trans (add_le_add_right (infDist_le_dist_of_mem (x := a) ht) 1)
  rw [dist_eq_norm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact (norm_two_sides (ha.sub ht')).trans (max_le_max (hr 1 (IsSelfAdjoint.one A))
    (hr (-1) (IsSelfAdjoint.one A).neg))

end PureSW
end


/-! Among the states on A × A vanishing on the antidiagonal copy of B, choose an extreme point
    that does not vanish identically on the antidiagonal copy of A. -/
noncomputable section
open Set Metric TopologicalSpace
open scoped ComplexOrder ComplexStarModule
namespace PureSW
variable {A : Type*} [CStarAlgebra A]

theorem exists_sa_outside (B : StarSubalgebra ℂ A) (hn : B ≠ ⊤) :
    ∃ a : A, IsSelfAdjoint a ∧ a ∉ B := by
  by_contra! h
  apply hn
  apply top_unique
  intro a _
  rw [← realPart_add_I_smul_imaginaryPart a]
  exact B.add_mem (h _ (ℜ a).property)
    ((subspace B).smul_mem _ (h _ (ℑ a).property))

theorem unit_of_real_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (hr : 1 ≤ z.re) : z = 1 := by
  have he := Complex.re_le_norm z
  have hre : z.re = 1 := le_antisymm (he.trans hz) hr
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply,hre] at hs
  exact Complex.ext hre (by simp only [Complex.one_im]; nlinarith)

theorem split_functional (B : StarSubalgebra ℂ A) [Nontrivial A]
    (a : A) (ha : IsSelfAdjoint a) :
    ∃ H ∈ states (A × A), (∀ b ∈ B, H (b,-b) = 0) ∧
      infDist a (B : Set A) ≤ (H (a,-a)).re := by
  let V := subspace (diagB B)
  let j : (A × A) →ₗ[ℂ] (A × A) := (LinearMap.fst ℂ A A).prod (-(LinearMap.snd ℂ A A))
  let q := V.mkQ.comp j
  let e : A × A := (1,-1)
  let d : A × A := (a,a)
  obtain ⟨F,hF,hf⟩ := exists_dual_vector'' ℂ (V.mkQ (e+d))
  have hbd (y : A × A) : ‖F (V.mkQ y)‖ ≤ ‖V.mkQ y‖ :=
    (F.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  let L := F.toLinearMap.comp q
  have hl (y) : ‖L y‖ ≤ 1 * ‖y‖ := by
    apply (hbd (j y)).trans
    apply (Submodule.Quotient.norm_mk_le V (j y)).trans
    change ‖(y.1,-y.2)‖ ≤ 1 * ‖y‖
    simp [Prod.norm_def]
  let H := L.mkContinuous 1 hl
  have hH : ‖H‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one hl
  have he : H 1 = F (V.mkQ e) := rfl
  have hd : H (a,-a) = F (V.mkQ d) := by
    change F (V.mkQ (a,- -a)) = _
    rw [neg_neg]
  have ht : 1 + infDist a (B : Set A) ≤ (H 1).re + (H (a,-a)).re := by
    rw [he,hd,← Complex.add_re,← map_add,← map_add,hf]
    exact split_distance B a ha
  have hd' : (H (a,-a)).re ≤ infDist a (B : Set A) := by
    apply (Complex.re_le_norm _).trans
    rw [hd]
    apply (hbd _).trans
    rw [quotient_norm_eq_infDist]
    have hi : Isometry (diagHom A) := Isometry.of_dist_eq fun x y => by
      change dist (x,x) (y,y) = _
      rw [Prod.dist_eq,max_self]
    exact (infDist_image (x := a) (t := (B : Set A)) hi).le
  have hu : H 1 = 1 := by
    apply unit_of_real_bound _ (by linarith)
    simpa only [norm_one,mul_one] using (H.le_opNorm 1).trans
      (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  refine ⟨H,state_of_contracting_unital hH hu,?_,by rw [hu,Complex.one_re] at ht; linarith⟩
  intro b hb
  have hm : V.mkQ (b,b) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ⟨b,hb,rfl⟩
  change F (V.mkQ (b,- -b)) = 0
  rw [neg_neg,hm,map_zero]

def balancedStates (B : StarSubalgebra ℂ A) : Set ((A × A) → ℂ) :=
  pointStates (A × A) ∩ {f | ∀ b : B, f (b.val,-b.val) = 0}

theorem balanced_compact (B : StarSubalgebra ℂ A) : IsCompact (balancedStates B) := by
  apply pointStates_compact.inter_right
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const

theorem balanced_convex (B : StarSubalgebra ℂ A) : Convex ℝ (balancedStates B) := by
  rintro _ ⟨⟨F,hF,rfl⟩,hf⟩ _ ⟨⟨G,hG,rfl⟩,hg⟩ a b ha hb hab
  let H := a • F + b • G
  have hn : ‖H‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
      hF.1,hG.1,mul_one,mul_one,hab]
  have he : H 1 = 1 := by
    change a • F 1 + b • G 1 = 1
    rw [state_apply_one hF,state_apply_one hG,← add_smul,hab,one_smul]
  refine ⟨⟨H,state_of_contracting_unital hn he,rfl⟩,?_⟩
  intro x
  change a • F (x.val,-x.val) + b • G (x.val,-x.val) = 0
  rw [show F (x.val,-x.val) = 0 from hf x,show G (x.val,-x.val) = 0 from hg x,
    smul_zero,smul_zero,zero_add]

theorem extreme_balanced (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (hn : B ≠ ⊤) :
    ∃ F ∈ states (A × A), (fun z => F z) ∈ (balancedStates B).extremePoints ℝ ∧
      ∃ a : A, F (a,-a) ≠ 0 := by
  obtain ⟨a,ha,hna⟩ := exists_sa_outside B hn
  let _ : Nontrivial A := ⟨a,0,fun h => hna (h ▸ B.zero_mem)⟩
  obtain ⟨H,hH,h0,hd⟩ := split_functional B a ha
  have hp : 0 < infDist a (B : Set A) :=
    (hB.notMem_iff_infDist_pos (show (B : Set A).Nonempty from ⟨0,B.zero_mem⟩)).mp hna
  let W : Set ((A × A) → ℂ) := {f | f (a,-a) = 0}
  have hc : Convex ℝ W := by
    intro f hf g hg r t _ _ _
    change r • f (a,-a) + t • g (a,-a) = 0
    rw [show f (a,-a) = 0 from hf,show g (a,-a) = 0 from hg,smul_zero,smul_zero,zero_add]
  by_contra hn'
  have hi : (balancedStates B).extremePoints ℝ ⊆ W := by
    intro f hf
    obtain ⟨F,hF,rfl⟩ := hf.1.1
    by_contra hh
    exact hn' ⟨F,hF,hf,a,hh⟩
  have he : balancedStates B ⊆ W := by
    rw [← closure_convexHull_extremePoints (balanced_compact B) (balanced_convex B)]
    exact closure_minimal (convexHull_min hi hc) (isClosed_eq (continuous_apply _) continuous_const)
  have hzero : H (a,-a) = 0 := he (show (fun z => H z) ∈ balancedStates B from
    ⟨⟨H,hH,rfl⟩,fun b => h0 _ b.property⟩)
  rw [hzero,Complex.zero_re] at hd
  exact (not_le.mpr hp) hd

end PureSW
end