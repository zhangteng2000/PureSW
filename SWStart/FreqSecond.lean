import SWStart.FreqProducts

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
/-- A joint spectral point in the corner z. The second band has centre t and radius δ. -/
def FreqJointPoint (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (Q : ℝ → ℝ → (H →L[ℂ] H) → Prop) (z : H →L[ℂ] H) (s t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a ∈ freqB S x, z*a=a ∧ a≠0 ∧
    AzBand d.m (closedBall s δ) (a x) ∧ Q t δ a

/-- Properties of the second flow used to eliminate mixed frequencies. -/
structure FreqSecond (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (e : H →L[ℂ] H) (Q : ℝ → ℝ → (H →L[ℂ] H) → Prop) : Prop where
  cut : ∀ {a f t u}, a ∈ freqB S x → e*a=a → FreqCenterProj (freqB S x) f →
    Q t u a → Q t u (f*a)
  star_band : ∀ {a t u}, a ∈ freqB S x → e*a=a → Q t u a → Q (-t) u (star a)
  mul_band : ∀ {a b t u t' u'}, a ∈ freqB S x → e*a=a → b ∈ freqB S x → e*b=b →
    Q t u a → Q t' u' b → Q (t+t') (u+u') (a*b)
  shift : ∀ {a t u}, a ∈ freqB S x → e*a=a → Q t u a →
    ∀ r, Q t u (d.m.U r*a*star (d.m.U r))
  filter : ∀ {a t u}, a ∈ freqB S x → e*a=a → Q t u a →
    ∀ g : AzTransfer, Q t u (azFilter d.freq_system g a)
  point : ∀ {a z s r t u}, FreqCenterProj (freqB S x) z → e*z=z → a ∈ freqB S x →
    z*a=a → a≠0 → 0 ≤ r → 0 ≤ u → AzBand d.m (closedBall s r) (a x) → Q t u a →
    ∃ v w : ℝ, |v-s| ≤ r ∧ |w-t| ≤ u ∧ FreqJointPoint d Q z v w

variable {Q : ℝ → ℝ → (H →L[ℂ] H) → Prop}

theorem FreqJointPoint.up (h : FreqJointPoint d Q z s t) (he : e*z=z) :
    FreqJointPoint d Q e s t := by
  intro δ hδ
  obtain ⟨a,ha,hza,hne,h₁,h₂⟩ := h δ hδ
  exact ⟨a,ha,by rw [← hza,← mul_assoc,he],hne,h₁,h₂⟩

theorem FreqCenterProj.band_cut (hz : FreqCenterProj (freqB S x) z) (hx : ‖x‖=1)
    (hδ : 0≤δ) (h : AzBand d.m (closedBall s δ) (a x)) :
    AzBand d.m (closedBall s δ) ((z*a) x) := by
  simpa only [zero_add,mul_apply_eq_comp] using
    azBandMove d.freq_system le_rfl hδ hz.mem (hz.band hx d) h

end PureSW
end
