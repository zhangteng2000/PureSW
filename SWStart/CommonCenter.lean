import SWStart.Factor
import SWStart.ExtremePair

/-! Extreme points under an antidiagonal constraint. Two-vector approximation and diagonal uniqueness reduce the question of
    central projections for the common restriction to a cyclic representation of the product algebra. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace ComplexOrder
namespace PureSW
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A)

theorem distinct_balanced_states {F : (A × A) →L[ℂ] ℂ} (hF : F ∈ states (A × A))
    (hb : (fun x => F x) ∈ balancedStates B) {a : A} (ha : F (a,-a) ≠ 0) :
    ∃ f ∈ states A, ∃ g ∈ states A, (∀ b ∈ B, f b = g b) ∧ f ≠ g := by
  have hv (b : A) (hb' : b ∈ B) : F (b,0) = F (0,b) := by
    have ht : F (b,-b) = 0 := hb.2 ⟨b,hb'⟩
    rw [show (b,-b) = ((b,0) : A × A) - (0,b) by simp,map_sub] at ht
    exact sub_eq_zero.mp ht
  have h1 : F (1,0) + F (0,1) = 1 := by
    rw [← map_add,show ((1,0) : A × A) + (0,1) = 1 by ext <;> simp]
    exact state_apply_one hF
  let f := (2 : ℂ) • F.comp (ContinuousLinearMap.inl ℂ A A)
  let g := (2 : ℂ) • F.comp (ContinuousLinearMap.inr ℂ A A)
  refine ⟨f,state_of_positive_unital ?_ ?_,g,state_of_positive_unital ?_ ?_,?_,?_⟩
  · intro x
    have hh := hF.2 (x,0)
    change 0 ≤ F (star x * x,star (0:A) * 0) at hh
    rw [mul_zero] at hh
    exact mul_nonneg (show (0:ℂ) ≤ 2 by norm_num) hh
  · change 2 * F (1,0) = 1
    rw [hv _ B.one_mem] at h1
    rw [two_mul,hv _ B.one_mem,h1]
  · intro x
    have hh := hF.2 (0,x)
    change 0 ≤ F (star (0:A) * 0,star x * x) at hh
    rw [mul_zero] at hh
    exact mul_nonneg (show (0:ℂ) ≤ 2 by norm_num) hh
  · change 2 * F (0,1) = 1
    rw [hv _ B.one_mem] at h1
    rw [two_mul,h1]
  · intro x hx
    change 2 * F (x,0) = 2 * F (0,x)
    rw [hv x hx]
  · intro h
    have ht : (2:ℂ) * F (a,0) = 2 * F (0,a) := DFunLike.congr_fun h a
    apply ha
    rw [show (a,-a) = ((a,0) : A × A) - (0,a) by simp,map_sub,
      mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ht,sub_self]

theorem states_of_proper (hB : IsClosed (B : Set A)) (hn : B ≠ ⊤) :
    ∃ f ∈ states A, ∃ g ∈ states A, (∀ b ∈ B, f b = g b) ∧ f ≠ g := by
  obtain ⟨F,hF,he,a,ha⟩ := extreme_balanced B hB hn
  exact distinct_balanced_states B hF he.1 ha

def NoCentralProjections (C : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ p : H →L[ℂ] H, star p = p → p*p = p → (∀ a ∈ C, Commute p a) →
     DoubleCommutes C p → p = 0 ∨ p = 1

variable (π : Rep (A × A) H)
abbrev commonImage := (diagB B).map π

theorem cyclic_corner_zero {v : H} (hd : DenseRange (cyclicMap π v)) (T : H →L[ℂ] H)
    (hc : ∀ a, Commute T (π a)) (hz : T v = 0) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply hd.induction_on (p := fun y => T y = (0:H)) x
    (isClosed_eq T.continuous continuous_const)
  intro a
  have ht : T (π a v) = π a (T v) := DFunLike.congr_fun (hc a).eq v
  rw [hz,map_zero] at ht
  exact ht

theorem balanced_corner {v : H} (hv : (fun x => vectorFunctional π v x) ∈ balancedStates B)
    {p : H →L[ℂ] H} (hp : DoubleCommutes (commonImage B π) p) (b : B) :
    vectorFunctional π (p v) (b.val,-b.val) = 0 := by
  have h := in_twoOrbit_closure hp (pairVec v 0)
  let f (w : Two H) := ⟪w.fst,π (b.val,-b.val) w.fst⟫_ℂ
  have hc : Continuous f := (WithLp.fstL 2 ℂ H H).continuous.inner
    ((π (b.val,-b.val)).continuous.comp (WithLp.fstL 2 ℂ H H).continuous)
  apply closure_minimal _ (isClosed_eq hc continuous_const)
    (show doubleOp p (pairVec v 0) ∈ closure (twoOrbit (commonImage B π) (pairVec v 0) :
      Set (Two H)) from h)
  rintro _ ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,rfl⟩
  change ⟪π (a,a) v,π (b.val,-b.val) (π (a,a) v)⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
  have he : star (a,a) * ((b.val,-b.val) * (a,a)) =
      (star a * (b.val*a),-(star a * (b.val*a))) := by
    ext <;> simp
  simp only [mul_assoc,he]
  change a ∈ B at ha
  have hsa : star a ∈ B := star_mem ha
  exact hv.2 ⟨_,B.mul_mem hsa (B.mul_mem b.property ha)⟩

theorem balanced_projection {v : H} (hd : DenseRange (cyclicMap π v))
    (hf : vectorFunctional π v ∈ states (A × A))
    (he : (fun z => vectorFunctional π v z) ∈ (balancedStates B).extremePoints ℝ)
    {p : H →L[ℂ] H} (hs : star p = p) (hi : p*p = p)
    (hc : ∀ a, Commute p (π a)) (hp : DoubleCommutes (commonImage B π) p) :
    p = 0 ∨ p = 1 := by
  by_cases h0 : p v = 0
  · exact Or.inl (cyclic_corner_zero π hd p hc h0)
  let q := 1-p
  have hq : DoubleCommutes (commonImage B π) q := fun T hT =>
    (Commute.one_right _).sub_right (hp T hT)
  have hq' (a) : Commute q (π a) := (Commute.one_left _).sub_left (hc a)
  by_cases h1 : q v = 0
  · exact Or.inr (sub_eq_zero.mp (cyclic_corner_zero π hd q hq' h1)).symm
  have hqs : star q = q := by unfold q; rw [star_sub,star_one,hs]
  have hqi : q*q = q := by unfold q; rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]
  have hform (t : H →L[ℂ] H) (ht : star t = t) (hit : t*t = t)
      (hct : ∀ a, Commute t (π a)) (a) :
      vectorFunctional π (t v) a = ⟪v,t (π a v)⟫_ℂ := by
    have h : star t * π a * t = t * π a := by rw [ht,mul_assoc,← (hct a).eq,← mul_assoc,hit]
    change ⟪t v,π a (t v)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg (fun y => ⟪v,y⟫_ℂ) (DFunLike.congr_fun h v)
  have hsum (a) : vectorFunctional π (p v) a + vectorFunctional π (q v) a =
      vectorFunctional π v a := by
    rw [hform p hs hi hc,hform q hqs hqi hq',← inner_add_right,← add_apply,
      show p+q = 1 by unfold q; abel,one_apply_eq_self]
    rfl
  have hn := hsum 1
  rw [vectorFunctional_one,vectorFunctional_one,state_apply_one hf,
    ← Complex.ofReal_add,← Complex.ofReal_one] at hn
  have balanced (t : H →L[ℂ] H) (ht : t v ≠ 0) (hT : DoubleCommutes (commonImage B π) t) :
      (fun z => (‖t v‖ ^ 2)⁻¹ • vectorFunctional π (t v) z) ∈ balancedStates B := by
    refine ⟨⟨_,vector_state π ht,rfl⟩,?_⟩
    intro b
    change (‖t v‖ ^ 2)⁻¹ • vectorFunctional π (t v) (b.val,-b.val) = 0
    rw [balanced_corner B π he.1 hT b,smul_zero]
  have heq := he.2 (balanced p h0 hp) (balanced q h1 hq) (by
    refine ⟨_,_,pow_pos (norm_pos_iff.mpr h0) 2,pow_pos (norm_pos_iff.mpr h1) 2,
      Complex.ofReal_injective hn,?_⟩
    funext z
    change ‖p v‖^2 • ((‖p v‖^2)⁻¹ • vectorFunctional π (p v) z) +
      ‖q v‖^2 • ((‖q v‖^2)⁻¹ • vectorFunctional π (q v) z) = _
    rw [smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)),
      smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1))]
    exact hsum z)
  let c : ℂ := ((‖p v‖^2 : ℝ) : ℂ)
  have hvec : p v = c • v := by
    apply ext_inner_left ℂ
    intro y
    apply hd.induction_on (p := fun z => ⟪z,p v⟫_ℂ = ⟪z,c • v⟫_ℂ) y
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    intro a
    have hh : (‖p v‖^2)⁻¹ • vectorFunctional π (p v) (star a) =
        vectorFunctional π v (star a) := congrFun heq (star a)
    have h' := congrArg (fun z : ℂ => ‖p v‖^2 • z) hh
    change ‖p v‖^2 • ((‖p v‖^2)⁻¹ • vectorFunctional π (p v) (star a)) =
      ‖p v‖^2 • vectorFunctional π v (star a) at h'
    rw [smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)),hform p hs hi hc] at h'
    change ⟪v,p (π (star a) v)⟫_ℂ = c * ⟪v,π (star a) v⟫_ℂ at h'
    have ht : p (π (star a) v) = π (star a) (p v) := DFunLike.congr_fun (hc _).eq v
    rw [ht,map_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right] at h'
    rw [inner_smul_right]
    exact h'
  have hx : p (p v) = p v := DFunLike.congr_fun hi v
  rw [hvec,map_smul,← hvec] at hx
  have hc1 : c = 1 := (smul_left_injective ℂ h0) (hx.trans (one_smul ℂ (p v)).symm)
  exfalso
  apply h1
  change v - p v = 0
  rw [hvec,hc1,one_smul,sub_self]

end PureSW
end