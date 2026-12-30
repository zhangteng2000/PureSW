import SWStart.EscapingCorner
import SWStart.EscapingCut
import SWStart.CopiesFull

/-! If the set of all vector functionals is norm nonseparable, countable amplification yields arbitrarily many pairwise disjoint extensions. -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H]
variable (B : StarSubalgebra ℂ A) {σ : Rep A H}

def Kills (π ρ : Rep A H) (p : H →L[ℂ] H) : Prop :=
  ∀ T : H →L[ℂ] H, (∀ a, T*ρ a = π a*T) → p*T = 0

theorem escaping_family (h : ¬ IsSeparable (vectorSet B σ)) (m : ℕ) :
    ∃ (π : Fin m → Rep A H) (p : Fin m → H →L[ℂ] H),
      (∀ i, ExtendsOn B σ (π i) ∧ star (p i) = p i ∧ p i*p i = p i ∧ p i ≠ 0 ∧
        ∀ a, Commute (p i) (π i a)) ∧
      ∀ i j, i ≠ j → Kills (π i) (π j) (p i) ∨ Kills (π j) (π i) (p j) := by
  induction m with
  | zero => exact ⟨fun _ => σ,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨π,p,hp,hd⟩ := ih
    obtain ⟨ρ,q,he,hs,hi,hn,hc,hk⟩ := escaping_corner B σ h π
    refine ⟨Fin.cons ρ π,Fin.cons q p,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨he,hs,hi,hn,hc⟩
      · simpa only [Fin.cons_succ] using hp j
    · intro i j
      revert j
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases (fun hn' => (hn' rfl).elim) (fun b _ => ?_) j
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact Or.inl (hk b)
      · intro j
        refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
        · simp only [Fin.cons_zero,Fin.cons_succ]
          exact Or.inr (hk a)
        · simp only [Fin.cons_succ]
          exact hd a b (fun heq => hab (congrArg Fin.succ heq))

theorem disjoint_of_nonseparable (hf : FactorImage (B.map σ))
    (h : ¬ IsSeparable (vectorSet B σ)) : DisjointSupply B (copiesRep σ) := by
  intro m
  obtain ⟨π,p,hp,hk⟩ := escaping_family B h m
  have hc (i : Fin m) : ∀ a ∈ B.map σ, Commute (p i) a := by
    rintro _ ⟨b,hb,rfl⟩
    change Commute (p i) (σ b)
    rw [← (hp i).1 b hb]
    exact (hp i).2.2.2.2 b
  choose v hv hr hvc using fun i => copies_full hf (hc i) (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2.1
  have hz (i) (a : A) : Commute (v i*star (v i)) (copiesRep (π i) a) := by
    rw [hr]
    exact ((hp i).2.2.2.2 a).map (diagonalEmbed H)
  refine ⟨fun i => cutRep (copiesRep (π i)) (v i) (hv i) (hz i),?_,?_⟩
  · intro i b hb
    change star (v i)*repeatOp (π i b)*v i = repeatOp (σ b)
    have hh : Commute (v i) (repeatOp (σ b)) := hvc i _ ⟨b,hb,rfl⟩
    rw [(hp i).1 b hb,mul_assoc,← hh.eq,← mul_assoc,hv,one_mul]
  · have hl (i j) (hh : Kills (π i) (π j) (p i)) :
        NoIntertwiner (cutRep (copiesRep (π i)) (v i) (hv i) (hz i))
          (cutRep (copiesRep (π j)) (v j) (hv j) (hz j)) := by
      apply cuts_kill (hv i) (hv j) (hz i) (hz j)
      rw [hr]
      exact copies_kill hh
    intro i j hij
    exact (hk i j hij).elim (hl i j) (fun hh => disjoint_symm (hl j i hh))

end PureSW
end