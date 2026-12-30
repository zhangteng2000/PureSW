import SWStart.FactorReduction

/-! Only matrix coefficients on a commuting family need to be controlled. Blocks of the finite decompositions may vanish. -/
noncomputable section
open Set TopologicalSpace
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def AbelianFlat (τ : Rep A H) : Prop :=
  ∀ S : Set (H →L[ℂ] H), (∀ T ∈ S, star T ∈ S) → (∀ T ∈ S, ∀ a, Commute T (τ a)) →
    (∀ T ∈ S, ∀ Z ∈ S, Commute T Z) →
    ∀ e x y : H, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ w ∈ unitary (H →L[ℂ] H), (∀ a, Commute w (τ a)) ∧
      ∀ T ∈ S, ‖T‖ ≤ 1 → ‖matrixTest (star w e) (star w x) (star w y) T‖ < ε

variable {U : H →L[ℂ] H} {D : ℕ → Set (H →L[ℂ] H)}

theorem rotate_levels (hu : U ∈ unitary (H →L[ℂ] H)) (h : HasLevels D) :
    HasLevels (rotate U D) := by
  obtain ⟨m,P,hp⟩ := h
  let c := conjugateRep (StarAlgHom.id ℂ (H →L[ℂ] H)) U hu
  refine ⟨m,fun n i => c (P n i),?_,fun n i => ⟨_,hp.mem n i,rfl⟩,?_⟩
  · intro n
    constructor
    · intro i
      rw [← map_star,(hp.part n).self]
    · intro i
      rw [← map_mul,(hp.part n).square]
    · intro i j hij
      rw [← map_mul,(hp.part n).orth i j hij,map_zero]
    · rw [← map_sum,(hp.part n).total,map_one]
  · intro n
    rintro _ ⟨t,ht,rfl⟩
    have ht' := hp.span n ht
    clear ht
    change c t ∈ Submodule.span ℂ (range fun i => c (P n i))
    induction ht' using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i,rfl⟩ := ht
      exact Submodule.subset_span (mem_range_self i)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul k a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

variable (B : StarSubalgebra ℂ A) (τ : Rep A H) {π : Rep A H}

def SmallChain (e x y : H) (ε : ℝ) (π : Rep A H) : Prop :=
  ∃ D : ℕ → Set (H →L[ℂ] H), Monotone D ∧ HasLevels D ∧
    (∀ n, ∀ d ∈ D n, ∀ b ∈ B, Commute d (τ b)) ∧ UniqueOnDiagonal B τ π D ∧
    ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 → (∀ b ∈ B, Commute T (τ b)) →
      (∀ n, ∀ d ∈ D n, Commute T d) → ‖matrixTest e x y T‖ < ε

theorem orbit_small_chain [SeparableSpace A] [SeparableSpace H] [IsClosed (B : Set A)]
    (hsep : SeparatesOn (B : Set A) (pureStates A))
    (hf : AbelianFlat τ) (ho : OrbitMember B τ τ π) {e : H} (he : ‖e‖ = 1) (x y : H)
    {ε : ℝ} (hε : 0 < ε) : SmallChain B τ e x y ε π := by
  obtain ⟨D,hm,hcomm,hs,hd,m,P,hp⟩ := spectral_diagonal τ
  have ht : ExtendsOn B τ τ := fun _ _ => rfl
  have hl := unique_of_determining B τ hsep ht hm hcomm hd hp
  let S := {T : H →L[ℂ] H | (∀ a, Commute T (τ a)) ∧ (∀ n, ∀ d ∈ D n, Commute T d)}
  have hstar : ∀ T ∈ S, star T ∈ S := by
    intro T ht
    constructor
    · intro a
      have ha := congrArg star (ht.1 (star a)).eq
      rw [star_mul,star_mul,← map_star,star_star] at ha
      exact ha.symm
    · intro n d h
      have ha := congrArg star (ht.2 n _ (hs n d h)).eq
      rw [star_mul,star_mul,star_star] at ha
      exact ha.symm
  have hab : ∀ T ∈ S, ∀ Z ∈ S, Commute T Z := fun T ht Z hz => hd T Z ht.1 ht.2 hz.2
  obtain ⟨u,hu,hc,hi⟩ := ho
  have hnorm : ‖star u e‖ = 1 := (iso_norm_apply (star_unitary_mem hu).1 e).trans he
  obtain ⟨w,hw,hwc,hbound⟩ := hf S hstar (fun _ h => h.1) hab (star u e) (star u x) (star u y)
    hnorm ε hε
  have hB (b : A) (hb : b ∈ B) : Commute (u*w) (τ b) := (hc b hb).mul_left (hwc b)
  have hπ (a : A) : u*w*τ a = π a*(u*w) := by
    rw [mul_assoc,(hwc a).eq,← mul_assoc,hi,mul_assoc]
  have hun := (unitary _).mul_mem hu hw
  refine ⟨rotate (u*w) D,fun _ _ h => image_mono (hm h),
    rotate_levels hun ⟨m,P,hp⟩,?_,rotate_unique B τ hun hB hπ hl,?_⟩
  · rintro n _ ⟨d,hd',rfl⟩ b hb
    exact (conjugate_commute hun (hB b hb) (hcomm n d hd' b).symm).symm
  · intro T hT hR hD
    rw [← unitary_tests hun]
    have hdt (n) (d) (hd' : d ∈ D n) : Commute (star (u*w)*T*(u*w)) d := by
      have heq : u*w*d = u*w*d*star (u*w)*(u*w) := by rw [mul_assoc _ (star (u*w)),hun.1,mul_one]
      exact pull_commute hun heq (hD n _ ⟨d,hd',rfl⟩)
    have hmt : star (u*w)*T*(u*w) ∈ S :=
      ⟨diagonal_centralizer B τ τ ht hcomm hs hl _
        (fun b hb => pull_commute hun (hB b hb).eq (hR b hb)) hdt,hdt⟩
    have hh := hbound _ hmt (pull_contract hun hT)
    rw [star_mul]
    rw [star_mul] at hh
    exact hh

end PureSW
end