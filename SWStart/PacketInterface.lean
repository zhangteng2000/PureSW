import SWStart.Companion

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D F : H →L[ℂ] H}

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x : H} {m : AzCalculus D F}

def azBack (m : AzCalculus D F) (a : H →L[ℂ] H) (t : ℝ) := m.U (-t) * a * m.U t

def AzPacketLower (d : StandardModular R x) : Prop :=
  ∀ (a p : H →L[ℂ] H), (∀ t, Commute p (d.m.U t)) →
  ∀ {γ δ : ℝ}, 0 < γ → 0 < δ → δ ≤ 1 →
    ∃ M : ℝ, 0 < M ∧
      ∀ {ι : Type} [Fintype ι] (A B : ι → H →L[ℂ] H),
      (∀ i, A i ∈ R) → (∀ i, B i ∈ R) → (∀ i, B i x = d.j.J (A i x)) →
      (∑ i, star (A i) * A i) = 1 → (∑ i, star (B i) * B i) = 1 →
      (∀ t ∈ Set.Icc (-M) M, γ ≤
        ∑ i, ‖p ((A i * azBack d.m a t - azBack d.m a t * A i) x)‖^2) →
      ∃ (K : Type) (_ : Fintype K) (s : K → ℝ) (Y : K → H →L[ℂ] H),
        (∀ j, Y j ∈ R) ∧ (∀ j, AzBand d.m (Metric.closedBall (s j) δ) (Y j x)) ∧
        (∀ y, ∑ j, ‖Y j y‖^2 ≤ 2 * ‖y‖^2) ∧
        (∀ y, ∑ j, ‖(Real.exp (s j):ℂ) • (star (Y j) y)‖^2 ≤ azRowConst^2 * (2 * ‖y‖^2)) ∧
        γ/4 ≤ ∑ j, ‖p ((Y j * a - a * Y j) x)‖^2

end PureSW
end
