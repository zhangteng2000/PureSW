import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import SWStart.States
import Mathlib.Analysis.CStarAlgebra.Basic

/-! The normalized extension fiber and the unitary conjugation action. Treat the weak-star topology and the dual norm separately. -/
noncomputable section
open Set TopologicalSpace Metric
namespace PureSW
variable {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]

def weakFibre (φ : B →L[ℂ] ℂ) : Set (WeakDual ℂ A) :=
  {f | ‖f.toStrongDual‖ ≤ 1 ∧ ∀ x : B, f (x : A) = φ x}

theorem weakFibre_compact (φ : B →L[ℂ] ℂ) : IsCompact (weakFibre B φ) := by
  have h : weakFibre B φ =
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ A) 1 ∩
      ⋂ x : B, {f : WeakDual ℂ A | f (x : A) = φ x} := by
    ext f
    simp only [weakFibre,mem_ofPred_eq,mem_inter_iff,mem_preimage,
      mem_closedBall,dist_zero_right,mem_iInter]
  rw [h]
  exact (WeakDual.isCompact_closedBall _ _).inter_right (isClosed_iInter fun x =>
    isClosed_eq (WeakDual.eval_continuous _) continuous_const)

theorem weakFibre_convex (φ : B →L[ℂ] ℂ) : Convex ℝ (weakFibre B φ) := by
  intro x hx y hy a b ha hb he
  constructor
  · have h := (convex_closedBall (0 : StrongDual ℂ A) 1)
      (show x.toStrongDual ∈ closedBall 0 1 by simpa only [mem_closedBall,dist_zero_right] using hx.1)
      (show y.toStrongDual ∈ closedBall 0 1 by simpa only [mem_closedBall,dist_zero_right] using hy.1)
      ha hb he
    rw [mem_closedBall,dist_zero_right] at h
    exact h
  · intro z
    change a • x (z : A) + b • y (z : A) = φ z
    rw [hx.2,hy.2,← add_smul,he,one_smul]

theorem weakFibre_state {φ : B →L[ℂ] ℂ} (hφ : φ ∈ states B)
    {f : WeakDual ℂ A} (hf : f ∈ weakFibre B φ) : f.toStrongDual ∈ states A :=
  state_of_contracting_unital hf.1 ((hf.2 (1:B)).trans (state_apply_one hφ))

def dualRotate (u : unitary B) (f : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual ({
    toFun := fun x => f (star u.val.val * x * u.val.val)
    map_add' := by intro x y; rw [mul_add,add_mul,map_add]
    map_smul' := by intro c x; rw [mul_smul_comm,smul_mul_assoc,map_smul]; rfl
    cont := f.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)
  } : A →L[ℂ] ℂ)

omit [IsClosed (B : Set A)] in
theorem dualRotate_cont (u : unitary B) : Continuous (dualRotate B u) :=
  WeakDual.continuous_of_continuous_eval fun a =>
    WeakDual.eval_continuous (star u.val.val * a * u.val.val)

omit [IsClosed (B : Set A)] in
theorem dualRotate_mul (u v : unitary B) (f : WeakDual ℂ A) :
    dualRotate B (u*v) f = dualRotate B u (dualRotate B v f) := by
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro a
  change f (star (u.val.val*v.val.val)*a*(u.val.val*v.val.val)) =
    f (star v.val.val*(star u.val.val*a*u.val.val)*v.val.val)
  simp only [star_mul,mul_assoc]

omit [IsClosed (B : Set A)] in
theorem dualRotate_one (f : WeakDual ℂ A) : dualRotate B 1 f = f := by
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro a
  change f (star (1:A)*a*1) = _
  rw [star_one,one_mul,mul_one]
  rfl

omit [IsClosed (B : Set A)] in
theorem dualRotate_le (u : unitary B) (f g : WeakDual ℂ A) :
    dist (dualRotate B u f).toStrongDual (dualRotate B u g).toStrongDual ≤
      dist f.toStrongDual g.toStrongDual := by
  rw [dist_eq_norm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  have hu : u.val.val ∈ unitary A :=
    ⟨congrArg (fun t : B => (t : A)) u.property.1,
     congrArg (fun t : B => (t : A)) u.property.2⟩
  have h := (f.toStrongDual - g.toStrongDual).le_opNorm (star u.val.val*a*u.val.val)
  rw [CStarRing.norm_mul_mem_unitary _ hu,CStarRing.norm_mem_unitary_mul _ (show star u.val.val ∈ unitary A from ⟨by rw [star_star]; exact hu.2,by rw [star_star]; exact hu.1⟩)] at h
  exact h

omit [IsClosed (B : Set A)] in
theorem dualRotate_dist (u : unitary B) (f g : WeakDual ℂ A) :
    dist (dualRotate B u f).toStrongDual (dualRotate B u g).toStrongDual =
      dist f.toStrongDual g.toStrongDual := by
  apply le_antisymm (dualRotate_le B u f g)
  have h := dualRotate_le B u⁻¹ (dualRotate B u f) (dualRotate B u g)
  rw [← dualRotate_mul,← dualRotate_mul,inv_mul_cancel,dualRotate_one,dualRotate_one] at h
  exact h

theorem dualRotate_invariant {φ : B →L[ℂ] ℂ} (htr : ∀ a b, φ (a*b) = φ (b*a))
    (u : unitary B) : MapsTo (dualRotate B u) (weakFibre B φ) (weakFibre B φ) := by
  intro x hx
  constructor
  · have h := dualRotate_le B u x 0
    have hz : dualRotate B u 0 = 0 := by apply WeakDual.toStrongDual.injective; apply ContinuousLinearMap.ext; intro; rfl
    rw [hz,map_zero,dist_zero_right,dist_zero_right] at h
    exact h.trans hx.1
  · intro b
    apply (hx.2 (star u.val * b * u.val)).trans
    rw [htr _ u.val,← mul_assoc,u.property.2,one_mul]

theorem central_of_rotate {f : WeakDual ℂ A} (hf : ∀ u : unitary B, dualRotate B u f = f)
    (a : A) (b : B) : f ((b:A) * a) = f (a * (b:A)) := by
  have hb : b ∈ Submodule.span ℂ (unitary B : Set B) := by
    rw [CStarAlgebra.span_unitary]; exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx =>
    have he := DFunLike.congr_fun (hf ⟨x,hx⟩) ((x:A)*a)
    change f (star (x:A)*((x:A)*a)*(x:A)) = f ((x:A)*a) at he
    have h : star (x:A)*(x:A) = 1 := congrArg (fun t : B => (t:A)) hx.1
    rwa [← mul_assoc, h,one_mul,eq_comm] at he
  | zero => simp
  | add a b _ _ ha hb => 
    change f (((a:A)+(b:A))*_) = f (_*((a:A)+(b:A)))
    rw [add_mul,mul_add,map_add,map_add,ha,hb]
  | smul c x _ hx =>
    change f ((c • (x:A))*a) = f (a*(c • (x:A)))
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,hx]

end PureSW
end