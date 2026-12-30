import SWStart.MatchVector
import SWStart.Diffuse

/-! Cyclic extensions of the same restricted state. Factoriality of the smaller bicommutant transfers to another cyclic representation. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H K : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (σ : Rep A H) (τ : Rep A K)

def Matched (x : H) (y : K) (w : H →L[ℂ] K) : Prop :=
  (∀ z, w z ∈ orbitSpace (τ.comp B.subtype) y) ∧
  (∀ z, w.adjoint z ∈ orbitSpace (σ.comp B.subtype) x) ∧
  (∀ a : B, w (σ a x) = τ a y) ∧
  (∀ a : B, w.adjoint (τ a y) = σ a x) ∧
  ∀ a : B, ∀ z, w (σ a z) = τ a (w z)

variable {B σ τ} {x : H} {y : K} {w : H →L[ℂ] K}

theorem match_adj (h : Matched B σ τ x y w) (a : B) (z : K) :
    w.adjoint (τ a z) = σ a (w.adjoint z) := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left (τ a),
    ← ContinuousLinearMap.adjoint_inner_left (σ a),ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,← map_star,
    ← map_star]
  exact congrArg (fun t => ⟪t,z⟫_ℂ) (h.2.2.2.2 (star a) v).symm

theorem match_vects (h : Matched B σ τ x y w) :
    w x = y ∧ w.adjoint y = x ∧ (∀ v, w (w.adjoint (w v)) = w v) := by
  obtain ⟨h1,_,h3,h4,_⟩ := h
  have hx := h3 1
  have hy := h4 1
  change w (σ 1 x) = τ 1 y at hx
  change w.adjoint (τ 1 y) = σ 1 x at hy
  rw [map_one,map_one,one_apply_eq_self,one_apply_eq_self] at hx hy
  refine ⟨hx,hy,fun v => ?_⟩
  apply orbit_ind (τ.comp B.subtype) y (P := fun t => w (w.adjoint t) = t)
    (isClosed_eq (w.continuous.comp w.adjoint.continuous) continuous_id) _ (h1 v)
  intro b
  change w (w.adjoint (τ b y)) = τ b y
  rw [h4,h3]

theorem push_commutes (h : Matched B σ τ x y w) {T : H →L[ℂ] H}
    (ht : ∀ a ∈ B.map σ, Commute T a) :
    ∀ a ∈ B.map τ, Commute (w.comp (T.comp w.adjoint)) a := by
  rintro _ ⟨b,hb,rfl⟩
  apply ContinuousLinearMap.ext
  intro z
  change w (T (w.adjoint (τ b z))) = τ b (w (T (w.adjoint z)))
  have he (t) : T (σ b t) = σ b (T t) := DFunLike.congr_fun (ht _ ⟨b,hb,rfl⟩).eq t
  rw [match_adj h ⟨b,hb⟩,he,h.2.2.2.2 ⟨b,hb⟩]

theorem pull_commutes_match (h : Matched B σ τ x y w) {T : K →L[ℂ] K}
    (ht : ∀ a ∈ B.map τ, Commute T a) :
    ∀ a ∈ B.map σ, Commute (w.adjoint.comp (T.comp w)) a := by
  rintro _ ⟨b,hb,rfl⟩
  apply ContinuousLinearMap.ext
  intro z
  change w.adjoint (T (w (σ b z))) = σ b (w.adjoint (T (w z)))
  have he (t) : T (τ b t) = τ b (T t) := DFunLike.congr_fun (ht _ ⟨b,hb,rfl⟩).eq t
  rw [h.2.2.2.2 ⟨b,hb⟩,he,match_adj h ⟨b,hb⟩]

set_option maxHeartbeats 650000 in
theorem match_factor [SeparableSpace A] [SeparableSpace K]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : FactorImage (B.map σ)) (h : Matched B σ τ x y w)
    (hy : ‖y‖ = 1) (hd : DenseRange (cyclicMap τ y)) : FactorImage (B.map τ) := by
  obtain ⟨hx,hy',_⟩ := match_vects h
  apply factor_of_projections _ hy
  intro p _ hi hc hp
  let M := fun (P : K →L[ℂ] K) => w.adjoint.comp (P.comp w)
  have hcent : ∀ a, Commute p (τ a) := by
    obtain ⟨D,hm,hc',hs,hmax,m,P,hP⟩ := spectral_diagonal τ
    have he : ExtendsOn B τ τ := fun _ _ => rfl
    have hu := unique_of_determining B τ hsep he hm hc' hmax hP
    apply diagonal_centralizer B τ τ he hc' hs hu p (fun b hb => hc _ ⟨b,hb,rfl⟩)
    intro n d h'
    apply Commute.symm
    apply hp
    rintro _ ⟨b,_,rfl⟩
    exact hc' n d h' b
  have hp' (T : H →L[ℂ] H) (ht : ∀ a ∈ B.map σ, Commute T a) (z : K) :
      w (T (w.adjoint (p z))) = p (w (T (w.adjoint z))) :=
    DFunLike.congr_fun (hp _ (push_commutes h ht)).eq z
  have hor : M p = 0 ∨ M (1-p) = 0 := by
    by_cases hz : M p = 0
    · exact Or.inl hz
    right
    apply full_support (commutant_factor hf)
      (show DoubleCommutes (commutantAlgebra (B.map σ)) (M p) from
        fun R hR => hR _ (commutant_iff.mpr (pull_commutes_match h hc))) hz
    intro a ha
    apply ContinuousLinearMap.ext
    intro z
    change w.adjoint ((1-p) (w (a (w.adjoint (p (w z)))))) = 0
    rw [hp' a (commutant_iff.mp ha),← mul_apply_eq_comp (1-p),sub_mul,one_mul,hi,sub_self,zero_apply,map_zero]
  have hw : w (w.adjoint (p y)) = p y := by
    have h' := hp' 1 (fun _ _ => Commute.one_left _) y
    rwa [one_apply_eq_self,one_apply_eq_self,hy',hx] at h'
  have ha : p y = 0 ∨ p y = y := by
    rcases hor with h0|h0
    · left
      have h' : w.adjoint (p (w x)) = 0 := DFunLike.congr_fun h0 x
      rw [hx] at h'
      rw [← hw,h',map_zero]
    · right
      have h' : w.adjoint ((1-p) (w x)) = 0 := DFunLike.congr_fun h0 x
      rw [hx,sub_apply,one_apply_eq_self,map_sub,hy',sub_eq_zero] at h'
      rw [← hw,← h',hx]
  rcases ha with h0|h1
  · left
    apply ContinuousLinearMap.ext
    intro z
    apply closure_minimal (s := range (cyclicMap τ y)) _
      (isClosed_eq p.continuous (0 : K →L[ℂ] K).continuous) (hd z)
    rintro _ ⟨a,rfl⟩
    change p (τ a y) = 0
    rw [← mul_apply_eq_comp,(hcent a).eq,mul_apply_eq_comp,h0,map_zero]
  · right
    apply ContinuousLinearMap.ext
    intro z
    apply closure_minimal (s := range (cyclicMap τ y)) _
      (isClosed_eq p.continuous (1 : K →L[ℂ] K).continuous) (hd z)
    rintro _ ⟨a,rfl⟩
    change p (τ a y) = τ a y
    rw [← mul_apply_eq_comp,(hcent a).eq,mul_apply_eq_comp,h1]

end PureSW
end