import SWStart.Probe
import Mathlib.Data.Nat.Pairing

/-! Compactness for pointwise convergence turns a countable purity criterion into a finite error bound for one prescribed element. -/
noncomputable section
open Set TopologicalSpace
open scoped ComplexOrder
namespace PureSW
variable {A : Type*} [CStarAlgebra A]

def pointStates (A : Type*) [CStarAlgebra A] : Set (A → ℂ) :=
  {f | ∃ F ∈ states A, (fun x => F x) = f}

theorem pointStates_compact : IsCompact (pointStates A) := by
  let K : Set (WeakDual ℂ A) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1
  let ev : WeakDual ℂ A → A → ℂ := fun g x => g x
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  have he : pointStates A = ev '' (K ∩ {g | g 1 = 1}) := by
    ext f
    constructor
    · rintro ⟨Φ,hΦ,rfl⟩
      refine ⟨StrongDual.toWeakDual Φ,⟨?_,state_apply_one hΦ⟩,rfl⟩
      change Φ ∈ Metric.closedBall (0 : StrongDual ℂ A) 1
      simpa only [Metric.mem_closedBall,dist_zero_right] using hΦ.1.le
    · rintro ⟨g,⟨hg,hg'⟩,rfl⟩
      have hn : ‖g.toStrongDual‖ ≤ 1 := by
        change g.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ A) 1 at hg
        simpa only [Metric.mem_closedBall,dist_zero_right] using hg
      exact ⟨g.toStrongDual,state_of_contracting_unital hn hg',rfl⟩
  rw [he]
  exact (hK.inter_right (isClosed_eq (WeakDual.eval_continuous (1:A)) continuous_const)).image
    (show Continuous ev from WeakDual.coeFn_continuous)

def badPairs (B : StarSubalgebra ℂ A) (a : A) (ε : ℝ) : Set ((A → ℂ) × (A → ℂ)) :=
  (pointStates A ×ˢ pointStates A) ∩
    ({p | ∀ b : B, p.1 b = p.2 b} ∩ {p | ε ≤ ‖p.1 a - p.2 a‖})

theorem badPairs_compact (B : StarSubalgebra ℂ A) (a : A) (ε : ℝ) :
    IsCompact (badPairs B a ε) := by
  apply (pointStates_compact.prod pointStates_compact).inter_right
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq ((continuous_apply _).comp continuous_fst)
      ((continuous_apply _).comp continuous_snd)
  · exact isClosed_le continuous_const (((continuous_apply a).comp continuous_fst).sub
      ((continuous_apply a).comp continuous_snd)).norm

variable [SeparableSpace A]
def probeAt (n : ℕ) (p : A × ℂ) : A := probe (denseSeq A (Nat.unpair n).1) p.1 p.2
def weightAt (n : ℕ) : ℝ := ((Nat.unpair n).2:ℝ) + 1
theorem weight_pos (n : ℕ) : 0 < weightAt n := by unfold weightAt; positivity

variable (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)]
theorem finite_probe_cover (hsep : SeparatesOn (B : Set A) (pureStates A))
    (a : A) {ε : ℝ} (hε : 0 < ε) (K : ℕ → Finset (A × ℂ)) :
    ∃ s : Finset ℕ, ∀ f ∈ states A, ∀ g ∈ states A, (∀ b ∈ B, f b = g b) →
      ε ≤ ‖f a - g a‖ → ∃ n ∈ s, ∀ p ∈ K n, 1 < (f (probeAt n p)).re * weightAt n := by
  let O (n : ℕ) : Set ((A → ℂ) × (A → ℂ)) :=
    {q | ∀ p : ↥(K n), 1 < (q.1 (probeAt n p.val)).re * weightAt n}
  have ho (n : ℕ) : IsOpen (O n) := by
    simp only [O,Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro p
    exact isOpen_lt continuous_const
      ((Complex.continuous_re.comp ((continuous_apply _).comp continuous_fst)).mul continuous_const)
  have hi : badPairs B a ε ⊆ ⋃ n, O n := by
    rintro ⟨_,_⟩ ⟨⟨⟨f,hf,rfl⟩,⟨g,hg,rfl⟩⟩,he,hd⟩
    by_contra hn
    have hp : f ∈ pureStates A := by
      apply pure_from_probes hf
      intro i k
      let n := Nat.pair i k
      have hno : ¬ ∀ p : ↥(K n), 1 < (f (probeAt n p.val)).re * weightAt n :=
        fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
      obtain ⟨p,hp⟩ := not_forall.mp hno
      have hl := (le_div_iff₀ (weight_pos n)).mpr (le_of_not_gt hp)
      exact ⟨p.val.1,p.val.2,by simpa only [n,probeAt,weightAt,Nat.unpair_pair] using hl⟩
    have eq := pure_vs_state B hsep hp hg (fun b hb => he ⟨b,hb⟩)
    change ε ≤ ‖f a - g a‖ at hd
    rw [eq,sub_self,norm_zero] at hd
    exact (not_le.mpr hε) hd
  obtain ⟨s,hs⟩ := (badPairs_compact B a ε).elim_finite_subcover O ho hi
  refine ⟨s,fun f hf g hg he hd => ?_⟩
  have h : ((fun x => f x),(fun x => g x)) ∈ badPairs B a ε :=
    ⟨⟨⟨f,hf,rfl⟩,⟨g,hg,rfl⟩⟩,fun b => he b b.property,hd⟩
  obtain ⟨n,hn,ho⟩ := mem_iUnion₂.mp (hs h)
  exact ⟨n,hn,fun p hp => ho ⟨p,hp⟩⟩

end PureSW
end