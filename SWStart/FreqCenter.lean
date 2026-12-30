import SWStart.CentralAverage

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
def FreqCenterProj (B : StarSubalgebra ℂ (H →L[ℂ] H)) (p : H →L[ℂ] H) : Prop :=
  p ∈ B ∧ p ∈ commutantAlgebra B ∧ star p=p ∧ p*p=p

def FreqSeeds (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H) (x : H)
    (e : H →L[ℂ] H) (r L : ℝ) : Prop :=
  ∀ z, FreqCenterProj B z → e*z=z → z≠0 → ∀ δ : ℝ, 0<δ →
    ∃ a ∈ B, z*a=a ∧ a≠0 ∧ ∀ f, FreqCenterProj B f →
      ‖star (f*a) x‖^2 ≤ L*‖(f*a) x‖^2 ∧
      ‖radFreq j r x (f*a)‖^2 ≤ δ*‖(f*a) x‖^2

def FreqMassSequence (B : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H) (x : H)
    (z : H →L[ℂ] H) (r m : ℝ) : Prop :=
  ∃ U : ℕ → H →L[ℂ] H, (∀ n, U n ∈ B) ∧ (∀ n, ‖U n‖≤1) ∧
    (∀ n, z*U n=U n) ∧ (∀ n, m*‖z x‖^2≤‖U n x‖^2) ∧
    Tendsto (fun n => ‖radFreq j r x (U n)‖) atTop (𝓝 0)

def freqCenterMass (L : ℝ) := radFreqMass ((1/(2*(1+L)))/4) 8

theorem freqCenterMass_pos (hL : 0<L) : 0<freqCenterMass L :=
  radFreqMass_pos (by positivity) _

theorem FreqCenterProj.mem (h : FreqCenterProj B p) : p ∈ B := h.1
theorem FreqCenterProj.com (h : FreqCenterProj B p) : p ∈ commutantAlgebra B := h.2.1
theorem FreqCenterProj.sa (h : FreqCenterProj B p) : star p=p := h.2.2.1
theorem FreqCenterProj.sq (h : FreqCenterProj B p) : p*p=p := h.2.2.2

theorem FreqCenterProj.commutes (h : FreqCenterProj B p) (ha : a ∈ B) : p*a=a*p :=
  (commutant_iff.mp h.com _ ha).eq

theorem FreqCenterProj.coeff (h : FreqCenterProj B p) (x : H) :
    qv p x=‖p x‖^2 := qv_proj h.sa h.sq x

end PureSW
end
