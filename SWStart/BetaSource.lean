import SWStart.LinkSource
import SWStart.FreqSeeds

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}
variable (h : BetaSource d e)

variable {m : StandardModular R x}

open MeasureTheory

variable {I J : Set ℝ}

theorem StandardModular.full_beta [SeparableSpace H] (d : StandardModular 𝓜 x)
    (hx : ‖x‖=1) (he : FreqCenterProj 𝓑 e) (hn : FreqNonabelian 𝓑 e) :
    BetaSource d e :=
  d.beta_source hx he (fun _ hr _ hL => d.freq_seeds hx hn hr hL)

universe w

theorem stable_of_beta_exclusion
    (h : ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (T : Set (K →L[ℂ] K)) (y : K)
      (d : StandardModular (StarSubalgebra.centralizer ℂ T) y) (e : K →L[ℂ] K),
      BetaSource d e → FreqNonabelian (freqB T y) e → e=0) : StableAbelian.{w} := by
  by_contra hn
  obtain ⟨K,h₁,h₂,h₃,h₄,T,y,hy,d,e,he,hne,hna⟩ := freq_corner_of_not_stable_abelian hn
  exact hne (h K T y d e (d.full_beta hy he hna) hna)

end PureSW
end
