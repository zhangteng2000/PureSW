import SWStart.Assembly
import SWStart.Lock

/-! 命题 4.2 的具体表示空间归约。
    只需选一个基准表示，提供不交表示和可调节的递增对角分解。
    拓扑、邻域控制、直和及 Baire 选点都由工程内的证明给出。 -/
noncomputable section
open Set TopologicalSpace
namespace PureSW
universe u v

variable {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)

/-- 任意多个两两不交、在 B 上都与基准表示相同的表示。 -/
def DisjointSupply : Prop :=
  ∀ m : ℕ, ∃ π : Fin m → Rep A H, (∀ i, ExtendsOn B ρ (π i)) ∧
    ∀ i j, i ≠ j → NoIntertwiner (π i) (π j)

/-- 第 n 层在投影的线性张成中，投影由 B 的交换子内的等距元给出。 -/
def FullPartition (S : Set (H →L[ℂ] H)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → (H →L[ℂ] H)), IsoPartition v ∧
    (∀ i, ∀ b ∈ B, Commute (v i) (ρ b)) ∧
    S ⊆ (Submodule.span ℂ (range fun i => v i * star (v i)) : Set (H →L[ℂ] H))

theorem centralBlock_of_supply (hs : DisjointSupply B ρ)
    {S : Set (H →L[ℂ] H)} (hp : FullPartition B ρ S) :
    ∃ w : Xset B ρ, CentralBlock (extRep B ρ w) S := by
  obtain ⟨m,v,hv,he,hle⟩ := hp
  obtain ⟨π,hπ,hd⟩ := hs m
  obtain ⟨σ,hσ,hc⟩ := assemble_central B ρ hv he π hπ hd S hle
  obtain ⟨w,hw⟩ := extRep_surjective B ρ σ hσ
  exact ⟨w,by rwa [hw]⟩

/-- 明确分出原稿中需要对角唯一性和小限制范数的条件。 -/
def SmallDiagonal (e x y : H) (ε : ℝ) (π : Rep A H) : Prop :=
  ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧ (∀ n, FullPartition B ρ (D n)) ∧
    UniqueOnDiagonal B ρ π D ∧
    ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ b ∈ B, Commute T (ρ b)) →
      (∀ n, ∀ d ∈ D n, Commute T d) → ‖matrixTest e x y T‖ < ε

def DenseDiagonals (e : H) : Prop :=
  ∀ x y : H, ∀ ε : ℝ, 0 < ε →
    Dense {z : Xset B ρ | SmallDiagonal B ρ e x y ε (extRep B ρ z)}

theorem blocks_of_diagonals (hs : DisjointSupply B ρ) {e : H} (hd : DenseDiagonals B ρ e) :
    BlockConditions B (extRep B ρ) e := by
  intro x y ε hε V hv hV
  obtain ⟨p,hp⟩ := hV
  obtain ⟨z,hz,D,hm,hfull,hu,hsmall⟩ := mem_closure_iff.mp (hd x y ε hε p) V hv hp
  refine ⟨z,hz,D,hm,?_,lock_extension B ρ hm hu V hv hz,
    fun n => centralBlock_of_supply B ρ hs (hfull n)⟩
  intro T ht hcom
  exact hsmall T ht (fun b hb => by rw [← extRep_fix B ρ z b hb]; exact hcom b hb)

theorem scalar_transfer (z : Xset B ρ)
    (h : ScalarCommutant (extRep B ρ z) (B : Set A)) :
    ScalarCommutant ρ (B : Set A) := by
  intro T ht
  exact h T (fun b hb => by rw [extRep_fix B ρ z b hb]; exact ht b hb)

theorem contradiction_of_diagonals [SeparableSpace A] [SeparableSpace H]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hr : ¬ ScalarCommutant ρ (B : Set A))
    (hs : DisjointSupply B ρ) {e : H} (hd : DenseDiagonals B ρ e) : False := by
  let _ : BaireSpace (Xset B ρ) := Xset_baire B ρ
  let _ : Nonempty (Xset B ρ) := Xset_nonempty B ρ
  exact contradiction_of_blocks B hsep (extRep B ρ) e (extRep_cont B ρ)
    (fun z w b hb => (extRep_fix B ρ z b hb).trans (extRep_fix B ρ w b hb).symm)
    (fun z h => hr (scalar_transfer B ρ z h)) (blocks_of_diagonals B ρ hs hd)

/-- 对角分解所用的表示论条件。无需给出任何抽象拓扑空间或 Baire 性的证明。 -/
def DiagonalConstruction : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → SeparableSpace A → SeparatesOn (B : Set A) (pureStates A) → B ≠ ⊤ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (ρ : Rep A H) (e : H),
      ‖e‖ = 1 ∧ ¬ ScalarCommutant ρ (B : Set A) ∧ DisjointSupply B ρ ∧ DenseDiagonals B ρ e

theorem blocks_of_construction (h : DiagonalConstruction.{u}) : BlockConstruction.{u} := by
  intro A _ B hB hA hsep hn
  let _ : SeparableSpace A := hA
  obtain ⟨K,_,_,_,_,π,e,he,hr,hs,hd⟩ := h A B hB hA hsep hn
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,Xset B π,inferInstance,
    Xset_baire B π,Xset_nonempty B π,extRep B π,e,he,extRep_cont B π,
    fun z w b hb => (extRep_fix B π z b hb).trans (extRep_fix B π w b hb).symm,
    fun z hz => hr (scalar_transfer B π z hz),blocks_of_diagonals B π hs hd⟩

theorem core_of_diagonals (h : DiagonalConstruction.{u}) : SeparableCase.{u} :=
  core_of_blocks (blocks_of_construction h)

theorem main_of_diagonals (h : DiagonalConstruction.{u}) : MainStatement.{u} :=
  main_of_core (core_of_diagonals h)

end PureSW
end
