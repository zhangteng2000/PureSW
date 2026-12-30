import SWStart.Partition

/-! Increasing finite decompositions by projections. A step operator at any finite level uses the same finite set of coefficients
    on all refinements. The compactness argument requires this uniform finiteness. -/
noncomputable section
open Set Filter
open scoped InnerProductSpace
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ → ℕ} (P : ∀ n, Fin (m n) → H →L[ℂ] H)

structure Refining : Prop where
  part : ∀ n, Partition (P n)
  split : ∀ n i k, n ≤ k → ∀ j, P k j * P n i = 0 ∨ P k j * P n i = P k j

variable (π : Rep A H)

def Piecewise (X : H →L[ℂ] H) : Prop :=
  ∃ K : Set A, K.Finite ∧ ∀ᶠ n in atTop, ∀ i, ∃ a ∈ K,
      P n i * X = π a * P n i ∧ X * P n i = π a * P n i

variable {P π}

theorem piecewise_base (hc : ∀ n i a, Commute (P n i) (π a)) (a : A) :
    Piecewise P π (π a) :=
  ⟨{a},finite_singleton _,Eventually.of_forall fun n i =>
    ⟨a,mem_singleton _,(hc n i a).eq,rfl⟩⟩

theorem split_reverse (h : Refining P) (n : ℕ) (i : Fin (m n)) (k : ℕ) (hk : n ≤ k)
    (j : Fin (m k)) :
    (P k j * P n i = 0 ∧ P n i * P k j = 0) ∨
    (P k j * P n i = P k j ∧ P n i * P k j = P k j) := by
  rcases h.split n i k hk j with e|e
  · exact Or.inl ⟨e,by simpa only [star_mul,(h.part n).self,(h.part k).self,star_zero] using congrArg star e⟩
  · exact Or.inr ⟨e,by simpa only [star_mul,(h.part n).self,(h.part k).self] using congrArg star e⟩

theorem piecewise_projection (h : Refining P) (π : Rep A H) (n : ℕ) (i : Fin (m n)) :
    Piecewise P π (P n i) := by
  refine ⟨{0,1},(finite_singleton _).insert _,?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  intro j
  rcases split_reverse h n i k hk j with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨0,by simp,by rw [e,map_zero,zero_mul],by rw [f,map_zero,zero_mul]⟩
  · exact ⟨1,by simp,by rw [e,map_one,one_mul],by rw [f,map_one,one_mul]⟩

/-- Allow different values in A on different blocks. -/
def stepAlgebra (h : Refining P) (hc : ∀ n i a, Commute (P n i) (π a)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {X | Piecewise P π X}
  zero_mem' := by simpa only [map_zero,mem_ofPred] using piecewise_base hc 0
  one_mem' := by simpa only [map_one,mem_ofPred] using piecewise_base hc 1
  algebraMap_mem' := by
    intro r
    rw [← π.commutes r]
    exact piecewise_base hc _
  add_mem' := by
    rintro X Y ⟨K,hK,hx⟩ ⟨L,hL,hy⟩
    refine ⟨image2 (· + ·) K L,hK.image2 _ hL,?_⟩
    filter_upwards [hx,hy] with n hX hY
    intro i
    obtain ⟨a,ha,e,f⟩ := hX i
    obtain ⟨b,hb,g,l⟩ := hY i
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,by rw [mul_add,e,g,map_add,add_mul],
      by rw [add_mul,f,l,map_add,add_mul]⟩
  mul_mem' := by
    rintro X Y ⟨K,hK,hx⟩ ⟨L,hL,hy⟩
    refine ⟨image2 (· * ·) K L,hK.image2 _ hL,?_⟩
    filter_upwards [hx,hy] with n hX hY
    intro i
    obtain ⟨a,ha,e,f⟩ := hX i
    obtain ⟨b,hb,g,l⟩ := hY i
    refine ⟨a*b,⟨a,ha,b,hb,rfl⟩,?_,?_⟩
    · rw [← mul_assoc,e,mul_assoc,g,map_mul,mul_assoc]
    · rw [mul_assoc,l,← (hc n i b).eq,← mul_assoc,f,mul_assoc,(hc n i b).eq,map_mul,mul_assoc]
  star_mem' := by
    rintro X ⟨K,hK,hx⟩
    refine ⟨star '' K,hK.image _,?_⟩
    filter_upwards [hx] with n hX
    intro i
    obtain ⟨a,ha,e,f⟩ := hX i
    have ec := congrArg star e
    have fc := congrArg star f
    simp only [star_mul,(h.part n).self,← map_star,(hc n i (star a)).eq] at ec fc
    exact ⟨star a,⟨a,ha,rfl⟩,fc,ec⟩

variable (P) (x : H)

/-- On every sufficiently fine block, the vector is a scalar multiple of the corresponding component of x.
    The scalars at all such levels belong to one finite set. -/
def stepVectors : Submodule ℂ H where
  carrier := {y | ∃ K : Set ℂ, K.Finite ∧ ∀ᶠ n in atTop, ∀ i, ∃ z ∈ K, P n i y = z • P n i x}
  zero_mem' := by
    refine ⟨{0},finite_singleton _,Eventually.of_forall fun n i => ⟨0,mem_singleton _,?_⟩⟩
    rw [map_zero,zero_smul]
  add_mem' := by
    rintro y z ⟨K,hK,hy⟩ ⟨L,hL,hz⟩
    refine ⟨image2 (· + ·) K L,hK.image2 _ hL,?_⟩
    filter_upwards [hy,hz] with n hY hZ
    intro i
    obtain ⟨a,ha,e⟩ := hY i
    obtain ⟨b,hb,f⟩ := hZ i
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,by rw [map_add,e,f,add_smul]⟩
  smul_mem' := by
    rintro a y ⟨K,hK,hy⟩
    refine ⟨(fun b => a*b) '' K,hK.image _,?_⟩
    filter_upwards [hy] with n hY
    intro i
    obtain ⟨b,hb,e⟩ := hY i
    exact ⟨a*b,⟨b,hb,rfl⟩,by rw [map_smul,e,mul_smul]⟩

omit [CompleteSpace H] in
theorem stepVectors_self : x ∈ stepVectors P x :=
  ⟨{1},finite_singleton _,Eventually.of_forall fun _ _ => ⟨1,mem_singleton _,(one_smul _ _).symm⟩⟩

variable {P}

theorem stepVectors_invariant (h : Refining P) (n : ℕ) (i : Fin (m n)) :
    MapsTo (P n i) (stepVectors P x : Set H) (stepVectors P x) := by
  rintro y ⟨K,hK,hy⟩
  refine ⟨insert 0 K,hK.insert _,?_⟩
  filter_upwards [hy,eventually_ge_atTop n] with k hY hk
  intro j
  rcases h.split n i k hk j with e|e
  · exact ⟨0,mem_insert _ _,by rw [zero_smul]; exact DFunLike.congr_fun e y⟩
  · obtain ⟨z,hz,he⟩ := hY j
    exact ⟨z,mem_insert_of_mem _ hz,(DFunLike.congr_fun e y).trans he⟩

end PureSW
end