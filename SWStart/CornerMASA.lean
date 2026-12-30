import SWStart.RestrictionExtension

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (R : StarSubalgebra ℂ (H →L[ℂ] H))

/-- The centralizer of a vector state contains a maximal abelian ∗-subalgebra. We use only multiplication in the concrete operator algebra. -/
def HasCentralizedMASA : Prop :=
  ∃ x : H, ‖x‖ = 1 ∧ ∃ D : StarSubalgebra ℂ (H →L[ℂ] H),
    D ≤ R ∧ (∀ d ∈ D, ∀ e ∈ D, Commute d e) ∧
    (∀ p ∈ R, (∀ d ∈ D, Commute p d) → p ∈ D) ∧
    (∀ d ∈ D, ∀ T ∈ R, ⟪x,d (T x)⟫_ℂ = ⟪x,T (d x)⟫_ℂ)

def SeparatingUnit : Prop :=
  ∃ x : H, ‖x‖ = 1 ∧ ∀ T ∈ R, T x = 0 → T = 0

theorem masa_projection_test {C D : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hd : D ≤ commutantAlgebra C) (ha : ∀ d ∈ D, ∀ e ∈ D, Commute d e)
    (hm : ∀ p ∈ commutantAlgebra C, (∀ d ∈ D, Commute p d) → p ∈ D)
    {p : H →L[ℂ] H} (hp : p ∈ commutantAlgebra C)
    (hc : ∀ d ∈ D, star d = d → d*d = d → Commute p d) : p ∈ D := by
  apply hm _ hp
  intro d h
  apply commute_of_projections ((C : Set (H →L[ℂ] H)) ∪ D)
  · rintro a (h|h)
    · exact Or.inl (star_mem h)
    · exact Or.inr (star_mem h)
  · intro e hs hi he
    apply hc _ _ hs hi
    apply hm
    · exact commutant_iff.mpr fun a h => he a (Or.inl h)
    · exact fun a h => he a (Or.inr h)
  · rintro a (h'|h')
    · exact commutant_iff.mp (hd h) _ h'
    · exact ha _ h _ h'

theorem separating_of_cyclic {π : Rep A H} {y : H}
    (hy : ‖y‖ = 1) (hd : DenseRange (cyclicMap π y)) :
    SeparatingUnit (commutantAlgebra ((⊤ : StarSubalgebra ℂ A).map π)) := by
  refine ⟨y,hy,fun T ht hT => ?_⟩
  apply ContinuousLinearMap.ext
  intro z
  apply hd.induction_on z (p := fun u => T u = (0 : H →L[ℂ] H) u)
    (isClosed_eq T.continuous (0 : H →L[ℂ] H).continuous)
  intro a
  change T (π a y) = 0
  have he : Commute T (π a) := commutant_iff.mp ht _ ⟨a,by trivial,rfl⟩
  rw [← mul_apply_eq_comp,he.eq,mul_apply_eq_comp,hT,map_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {σ : Rep A H} {π : Rep A K} {w : H →L[ℂ] K}

def cornerPull (w : H →L[ℂ] K) (T : K →L[ℂ] K) : H →L[ℂ] H :=
  w.adjoint.comp (T.comp w)

def cornerPush (w : H →L[ℂ] K) (p : H →L[ℂ] H) : K →L[ℂ] K :=
  w.comp (p.comp w.adjoint)

theorem pull_star (w : H →L[ℂ] K) (T : K →L[ℂ] K) :
    star (cornerPull w T) = cornerPull w (star T) := by
  simp only [cornerPull,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem pull_mul (hw : ∀ v, w (w.adjoint v) = v) (T U : K →L[ℂ] K) :
    cornerPull w T * cornerPull w U = cornerPull w (T*U) := by
  apply ContinuousLinearMap.ext
  intro v
  change w.adjoint (T (w (w.adjoint (U (w v))))) = w.adjoint (T (U (w v)))
  rw [hw]

theorem corner_commutes (hw : ∀ v, w (w.adjoint v) = v) {p : H →L[ℂ] H} {T : K →L[ℂ] K}
    (h : Commute p (cornerPull w T)) : Commute (cornerPush w p) T := by
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg w (DFunLike.congr_fun h.eq (w.adjoint v))
  change w (p (w.adjoint (T (w (w.adjoint v))))) =
    w (w.adjoint (T (w (p (w.adjoint v))))) at he
  rw [hw,hw] at he
  exact he

theorem corner_center (hw : ∀ v, w (w.adjoint v) = v) {p T : H →L[ℂ] H} {y : K}
    (hc : Commute p (cornerPull w 1))
    (hy : ⟪y,cornerPush w p (cornerPush w T y)⟫_ℂ = ⟪y,cornerPush w T (cornerPush w p y)⟫_ℂ) :
    ⟪w.adjoint y,p (T (w.adjoint y))⟫_ℂ = ⟪w.adjoint y,T (p (w.adjoint y))⟫_ℂ := by
  have he (z : H) : p (w.adjoint (w z)) = w.adjoint (w (p z)) := DFunLike.congr_fun hc.eq z
  have hk : w.adjoint (w (p (w.adjoint y))) = p (w.adjoint y) := by rw [← he,hw]
  change ⟪y,w (p (w.adjoint (w (T (w.adjoint y)))))⟫_ℂ =
    ⟪y,w (T (w.adjoint (w (p (w.adjoint y)))))⟫_ℂ at hy
  rw [he,hw,hk] at hy
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  exact hy

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {σ : Rep A H} {π : Rep A K} {w : H →L[ℂ] K}

set_option maxHeartbeats 540000 in
theorem pull_masa {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    {x : H} {y : K} (h : Matched B σ π x y w) (hw : ∀ v, w (w.adjoint v) = v)
    (hd : HasCentralizedMASA (commutantAlgebra (B.map π))) :
    ∃ u : H, ‖u‖ = 1 ∧ RestrictionFamily B σ u := by
  obtain ⟨z,hz,D,hD,ha,hm,he⟩ := hd
  let G := {p : H →L[ℂ] H | ∃ d ∈ D, star d = d ∧ d*d = d ∧ p = cornerPull w d}
  have hg : ReducingFamily (σ.comp B.subtype) G := by
    rintro _ ⟨d,hd,hs,hi,rfl⟩
    refine ⟨by rw [pull_star,hs],by rw [pull_mul hw,hi],?_,?_⟩
    · intro b
      exact pull_commutes_match h (commutant_iff.mp (hD hd)) _ ⟨b.val,b.property,rfl⟩
    · rintro _ ⟨e,he,_,_,rfl⟩
      change cornerPull w d * cornerPull w e = cornerPull w e * cornerPull w d
      rw [pull_mul hw,pull_mul hw,(ha _ hd _ he).eq]
  obtain ⟨F,hGF,_,hF,hmax⟩ := maximal_over hg
  have hn : ‖w.adjoint z‖ = 1 := by
    have hs : ‖w.adjoint z‖^2 = ‖z‖^2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ContinuousLinearMap.adjoint_inner_left,hw,
        inner_self_eq_norm_sq]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs).trans hz
  refine ⟨w.adjoint z,hn,F,hF,fun p hs hi hp => hmax p hs hi (fun b => hp _ b.property),?_⟩
  intro p hp T ht
  have hc := (hF p hp).2.2.2
  have hp' : ∀ a ∈ B.map σ, Commute p a := by
    rintro _ ⟨b,hb,rfl⟩
    exact (hF p hp).2.2.1 ⟨b,hb⟩
  have hmem : cornerPush w p ∈ D := by
    apply masa_projection_test hD ha hm (commutant_iff.mpr (push_commutes h hp'))
    exact fun d hd hs hi => corner_commutes hw (hc _ (hGF ⟨d,hd,hs,hi,rfl⟩))
  apply corner_center hw (hc _ (hGF ⟨1,D.one_mem,star_one _,one_mul _,rfl⟩))
  exact he _ hmem _ (commutant_iff.mpr (push_commutes h (commutant_iff.mp ht)))

end PureSW
end