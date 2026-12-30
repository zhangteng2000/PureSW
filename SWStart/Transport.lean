import SWStart.Transfer

/-! Unitary conjugation preserves the extension compactification, diagonal uniqueness, and decompositions by isometries. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace PureSW
variable {R : Type*} [CStarAlgebra R] {u : R}

theorem star_unitary_mem (hu : u ∈ unitary R) : star u ∈ unitary R := by
  constructor
  · rw [star_star,hu.2]
  · rw [star_star,hu.1]

theorem star_commutes_of_unitary (hu : u ∈ unitary R) {x : R} (hc : Commute u x) :
    Commute (star u) x := by
  have he : u*x*star u = x := by rw [hc.eq,mul_assoc,hu.2,mul_one]
  calc
    star u*x = star u*(u*x*star u) := by rw [he]
    _ = x*star u := by rw [← mul_assoc,← mul_assoc,hu.1,one_mul]

theorem pull_commute (hu : u ∈ unitary R) {x y T : R}
    (he : u * x = y * u) (ht : Commute T y) : Commute (star u*T*u) x := by
  have hy : star u*y = x*star u := by
    calc
      star u*y = star u*y*(u*star u) := by rw [hu.2,mul_one]
      _ = _ := by rw [← mul_assoc, mul_assoc (star u) y, ← he,← mul_assoc,hu.1,one_mul]
  calc
    star u*T*u*x = star u*(T*y)*u := by rw [mul_assoc,he]; simp only [mul_assoc]
    _ = x*(star u*T*u) := by rw [ht.eq,← mul_assoc,hy]; simp only [mul_assoc]

theorem pull_contract (hu : u ∈ unitary R) {T : R} (ht : ‖T‖ ≤ 1) :
    ‖star u*T*u‖ ≤ 1 := by
  have h := (NonUnitalStarAlgHom.norm_apply_le
    (conjugateRep (StarAlgHom.id ℂ R) _ (star_unitary_mem hu)) T).trans ht
  change ‖star u*T*star (star u)‖ ≤ 1 at h
  rwa [star_star] at h

theorem unitary_times_partition (hu : u ∈ unitary R)
    {n : ℕ} {v : Fin n → R} (hv : IsoPartition v) :
    IsoPartition (fun i => u*v i) := by
  constructor
  · intro i
    rw [star_mul,mul_assoc,← mul_assoc (star u),hu.1,one_mul,hv.iso]
  · intro i j h
    rw [star_mul,mul_assoc,← mul_assoc (star u),hu.1,one_mul,hv.orth i j h]
  · calc
      _ = u * (∑ i, v i * star (v i)) * star u := by
        simp only [star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      _ = 1 := by rw [hv.total,mul_one,hu.2]

variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : StarSubalgebra ℂ A) (ρ : Rep A H)
variable {U : H →L[ℂ] H}

def rotate (U : H →L[ℂ] H) (D : ℕ → Set (H →L[ℂ] H)) (n : ℕ) :=
  (fun t => U*t*star U) '' D n

theorem rotate_partition (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ b ∈ B, Commute U (ρ b)) {D : ℕ → Set (H →L[ℂ] H)} (n : ℕ)
    (hp : FullPartition B ρ (D n)) : FullPartition B ρ (rotate U D n) := by
  obtain ⟨m,v,hv,hc',hs⟩ := hp
  refine ⟨_,_,unitary_times_partition hu hv,fun i b hb => (hc b hb).mul_left (hc' i b hb),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' := hs ht
  clear ht
  change U*t*star U ∈ Submodule.span ℂ (range fun i => U*v i*star (U*v i))
  induction ht' using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    exact Submodule.subset_span ⟨i,by simp only [star_mul,mul_assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,add_mul]; exact Submodule.add_mem _ ha hb
  | smul k a _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- The continuous coefficient intertwining relations are closed. Projection along a compact factor extends conjugation from representations to their closure. -/
theorem envelope_pullback (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ b ∈ B, Commute U (ρ b)) (p : Envelope B ρ) :
    ∃ q : Envelope B ρ, ∀ a, U * observe B ρ q a = observe B ρ p a * U := by
  let _ : CompactSpace (Envelope B ρ) := compact_envelope B ρ
  let K : Set (Envelope B ρ × Envelope B ρ) := {r | ∀ a : A, ∀ x y : H,
    ⟪U.adjoint y,observe B ρ r.2 a x⟫_ℂ = ⟪y,observe B ρ r.1 a (U x)⟫_ℂ}
  have hk : IsClosed K := by
    simp only [K,Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((observe_cont B ρ a x (U.adjoint y)).comp continuous_snd)
        ((observe_cont B ρ a (U x) y).comp continuous_fst)
  have hi : Xset B ρ ⊆ Prod.fst '' K := by
    intro r hr
    let z : Xset B ρ := ⟨r,hr⟩
    let π := extRep B ρ z
    let τ := conjugateRep π (star U) (star_unitary_mem hu)
    have he : ExtendsOn B ρ τ := by
      intro b hb
      have ht : Commute (star U) (π b) := by
        rw [show π b = ρ b from extRep_fix B ρ z b hb]
        exact star_commutes_of_unitary hu (hc b hb)
      exact (conjugate_fixed π (star_unitary_mem hu) ht).trans (extRep_fix B ρ z b hb)
    obtain ⟨w,hw⟩ := extRep_surjective B ρ τ he
    refine ⟨(r,w.val),?_,rfl⟩
    intro a x y
    have eq : U * observe B ρ w.val a = observe B ρ r a * U := by
      rw [← extRep_eq,hw,show observe B ρ r a = π a from (extRep_eq B ρ z a).symm]
      change U * (star U * π a * star (star U)) = π a * U
      rw [star_star,← mul_assoc,← mul_assoc,hu.2,one_mul]
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun v => ⟪y,v⟫_ℂ) (DFunLike.congr_fun eq x)
  obtain ⟨⟨r,q⟩,hr,rfl⟩ := closure_minimal hi (isClosedMap_fst_of_compactSpace _ hk)
    (dense_Xset B ρ p)
  refine ⟨q,fun a => ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_⟩
  have hh := hr a x y
  rw [ContinuousLinearMap.adjoint_inner_left] at hh
  exact hh

theorem rotate_unique (hu : U ∈ unitary (H →L[ℂ] H)) (hc : ∀ b ∈ B, Commute U (ρ b))
    {π τ : Rep A H} (he : ∀ a, U*τ a = π a*U) {D : ℕ → Set (H →L[ℂ] H)}
    (hl : UniqueOnDiagonal B ρ τ D) : UniqueOnDiagonal B ρ π (rotate U D) := by
  intro p hp a
  obtain ⟨q,hq⟩ := envelope_pullback B ρ hu hc p
  have hz (n : ℕ) (d : H →L[ℂ] H) (hd : d ∈ D n) (b : A) :
      Commute d (observe B ρ q b) := by
    have h := pull_commute hu (hq b) (hp n _ ⟨d,hd,rfl⟩ b)
    rw [← mul_assoc,← mul_assoc,hu.1,one_mul,mul_assoc,hu.1,mul_one] at h
    exact h
  have h := hq a
  rw [hl q hz a,he] at h
  have hh := congrArg (fun x => x * star U) h
  simpa only [mul_assoc,hu.2,mul_one] using hh.symm

end PureSW
end