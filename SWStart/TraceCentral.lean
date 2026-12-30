import SWStart.WeakFixed
import SWStart.WeakFibre

/-! For a tracial state with a norm-separable extension fiber, construct an extension whose centralizer contains all of B. -/
noncomputable section
open Set TopologicalSpace Metric
namespace PureSW
variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]

theorem trace_central_extension {φ : B →L[ℂ] ℂ} (hφ : φ ∈ states B)
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (hsep : IsSeparable (WeakDual.toStrongDual '' weakFibre B φ)) :
    ∃ f ∈ states A, (∀ b : B, f (b:A) = φ b) ∧ ∀ a : A, ∀ b : B, f ((b:A)*a) = f (a*(b:A)) := by
  have hn : (weakFibre B φ).Nonempty := by
    obtain ⟨f,hf,he⟩ := state_extension B hφ
    exact ⟨StrongDual.toWeakDual f,hf.1.le,he⟩
  have hb : Bornology.IsBounded (WeakDual.toStrongDual '' weakFibre B φ) := by
    apply (isBounded_closedBall (x := (0 : StrongDual ℂ A)) (r := 1)).subset
    rintro _ ⟨f,hf,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hf.1
  have hi (u : unitary B) : ∃ v, ∀ f, dualRotate B v (dualRotate B u f) = f ∧
      dualRotate B u (dualRotate B v f) = f := by
    refine ⟨u⁻¹,fun f => ?_⟩
    rw [← dualRotate_mul,← dualRotate_mul,inv_mul_cancel,mul_inv_cancel,dualRotate_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨f,hf,he⟩ := weak_fixed (dualRotate B) (dualRotate_cont B) ⟨1,dualRotate_one B⟩
    (fun u v => ⟨u*v,dualRotate_mul B u v⟩) hi (dualRotate_dist B) (weakFibre B φ)
    (weakFibre_compact B φ) hn (dualRotate_invariant B htr) (weakFibre_convex B φ) hsep hb
  exact ⟨f.toStrongDual,weakFibre_state B hφ hf,hf.2,central_of_rotate B he⟩

end PureSW
end