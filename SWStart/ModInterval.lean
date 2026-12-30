import SWStart.Pencil

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev AzInterval := Set.Icc (-1 : ℝ) 1

def azCoord : C(AzInterval,ℂ) := ⟨fun t => (t.val:ℂ), by fun_prop⟩

def azRoot : C(AzInterval,ℂ) := ⟨fun t => (Real.sqrt (1-t.val^2):ℂ), by fun_prop⟩

def azPhase (s t : ℝ) : ℂ :=
  Complex.exp (((s:ℂ) * Complex.I / 2) * ((Real.log (1+t)-Real.log (1-t):ℝ):ℂ))

structure AzCalculus (D F : H →L[ℂ] H) where
  ev : C(AzInterval,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)
  coord : ev azCoord = D
  root : ev azRoot = F
  U : ℝ → H →L[ℂ] H
  mul_phase (s : ℝ) (f g : C(AzInterval,ℂ)) (h : ∀ t, g t = azPhase s t.val * f t) :
    U s * ev f = ev g
  unitary (s : ℝ) : U s ∈ unitary (H →L[ℂ] H)
  star_U (s : ℝ) : star (U s) = U (-s)
  U_zero : U 0 = 1
  dense : Dense {x : H | ∃ (ρ : ℝ) (f : C(AzInterval,ℂ)) (y : H), 0 < ρ ∧ ρ < 1 ∧
    (∀ t : AzInterval, ρ < |t.val| → f t = 0) ∧ x = ev f y}

end PureSW
end