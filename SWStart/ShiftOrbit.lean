import SWStart.Approx
import SWStart.StableSets

/-! Prove density of the orbit of the reference representation assuming only a pure shift in its commutant.
    Strong approximation at finite levels allows inequivalent projections in the original decomposition. -/
noncomputable section
open Set Filter TopologicalSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (τ : Rep A H)

theorem orbit_dense_shift [SeparableSpace A] [SeparableSpace H] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A)) (hshift : ShiftModel τ) :
    Dense {z : Xset B τ | OrbitMember B τ τ (extRep B τ z)} := by
  intro z
  apply mem_closure_iff.mpr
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
  obtain ⟨w,hw,hc'⟩ := orbit_partition B τ τ (fun _ _ => rfl) (model_shifts B τ hshift).1 (hfull k)
  exact ⟨w,hk w hc',hw⟩

end PureSW
end