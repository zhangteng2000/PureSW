import SWStart.Dichotomy
import SWStart.DisjointDistance

/-! Near a common point of continuity, two extensions of infinite multiplicity cannot be disjoint. -/
noncomputable section
open Set TopologicalSpace Metric Filter
open scoped Topology InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem orbit_dense_member [SeparableSpace A] [SeparableSpace H] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    {π : Rep A H} (hext : ExtendsOn B τ π) (hi : InfiniteMultiplicity π) :
    Dense {z : Xset B τ | OrbitMember B τ π (extRep B τ z)} := by
  intro z
  apply _root_.mem_closure_iff.mpr
  intro V hv hz
  obtain ⟨U,ho,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨D,hm,hc,_,hd,m,P,hp⟩ := spectral_diagonal (extRep B τ z)
  have he : ExtendsOn B τ (extRep B τ z) := extRep_fix B τ z
  have hl := unique_of_determining B τ hsep he hm hc hd hp
  obtain ⟨n,hn⟩ := neighborhood_layer B τ hm hl (z := z) rfl ho hz
  have hb (i : Fin (m n)) (b : A) (h : b ∈ B) : Commute (P n i) (τ b) := by
    rw [← he b h]
    exact hc _ _ (hp.mem n i) b
  obtain ⟨Q,hq,hfull,ht⟩ := approx_full B τ hshift (hp.part n) hb
  obtain ⟨k,hk⟩ := (stable_neighborhood B τ (hp.part n) hq ht ho (hp.span n) (hn n le_rfl)).exists
  obtain ⟨w,hw,hc'⟩ := orbit_partition B τ π hext hi (hfull k)
  exact ⟨w,hk w hc',hw⟩

theorem vector_at (π : Rep A H) (x : H) (a : A) :
    vectorFunctional π x a = ⟪x,π a x⟫_ℂ := rfl

set_option maxHeartbeats 900000 in
theorem vector_on_orbit {π ρ : Rep A H} (h : OrbitMember B τ π ρ) {x : H} (hx : ‖x‖ = 1) :
    ∃ y, ‖y‖ = 1 ∧ vectorFunctional ρ x = vectorFunctional π y := by
  obtain ⟨u,hu,_,hi⟩ := h
  refine ⟨star u x,(unitary_preserves_norm (star_unitary_mem hu) x).trans hx,?_⟩
  apply ContinuousLinearMap.ext
  intro a
  rw [vector_at,vector_at]
  have he : u (star u x) = x := DFunLike.congr_fun hu.2 x
  have ha : u (π a (star u x)) = ρ a (u (star u x)) := DFunLike.congr_fun (hi a) _
  have hh := unitary_inner hu (star u x) (π a (star u x))
  rw [ha,he] at hh
  exact hh

set_option maxHeartbeats 600000 in
theorem no_disjoint_at_point [SeparableSpace A] [SeparableSpace H] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ)
    (hpt : NormPoint B τ) {e : H} (he : ‖e‖ = 1)
    {π ρ : Rep A H} (hp : ExtendsOn B τ π) (hq : ExtendsOn B τ ρ)
    (hi : InfiniteMultiplicity π) (hj : InfiniteMultiplicity ρ) :
    ¬ NoIntertwiner π ρ := by
  intro h
  obtain ⟨z,hz⟩ := hpt
  let f := fun w => vectorFunctional (extRep B τ w) e
  have hv : f ⁻¹' ball (f z) (1/8) ∈ 𝓝 z := (hz e).preimage_mem_nhds (ball_mem_nhds _ (by norm_num))
  obtain ⟨U,hu,ho,hzu⟩ := mem_nhds_iff.mp hv
  obtain ⟨v,hv,hv'⟩ := _root_.mem_closure_iff.mp (orbit_dense_member B τ hsep hshift hp hi z) U ho hzu
  obtain ⟨w,hw,hw'⟩ := _root_.mem_closure_iff.mp (orbit_dense_member B τ hsep hshift hq hj z) U ho hzu
  obtain ⟨x,hx,hv''⟩ := vector_on_orbit B τ hv' he
  obtain ⟨y,hy,hw''⟩ := vector_on_orbit B τ hw' he
  have hl : dist (f v) (f w) < 1/4 := by
    have h1 : dist (f v) (f z) < 1/8 := hu hv
    have h2 : dist (f w) (f z) < 1/8 := hu hw
    rw [dist_comm (f w)] at h2
    linarith [dist_triangle (f v) (f z) (f w)]
  obtain ⟨t,ht,_⟩ := hi 2 (by decide)
  unfold f at hl
  rw [hv'',hw''] at hl
  exact (not_lt_of_ge (disjoint_distance h ht hx hy)) hl

end PureSW
end