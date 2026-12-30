import SWStart.Sign

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a fixed finite decomposition, the extension may depend on the test vector. -/
def Adapted (B : StarSubalgebra ℂ A) (τ : Rep A H) (E : Set (H →L[ℂ] H))
    (Z : H →L[ℂ] H) (x : H) : Prop :=
  ∃ π : Rep A H, ExtendsOn B τ π ∧ (∀ p ∈ E, ∀ a, Commute p (π a)) ∧
    ∃ F, ReducingFamily π F ∧ ∀ T ∈ commutantAlgebra (B.map τ),
      (∀ q ∈ F, Commute T q) → evalSign Z x T = 0

def blocks (B : StarSubalgebra ℂ A) (τ : Rep A H) (E : Set (H →L[ℂ] H)) :=
  commutantAlgebra (B.map τ) ⊓ StarSubalgebra.centralizer ℂ E

theorem blocks_iff {B : StarSubalgebra ℂ A} {τ : Rep A H} {E : Set (H →L[ℂ] H)}
    {T : H →L[ℂ] H} :
    T ∈ blocks B τ E ↔ T ∈ commutantAlgebra (B.map τ) ∧
      ∀ p ∈ E, Commute p T ∧ Commute (star p) T := by
  change (_ ∧ T ∈ StarSubalgebra.centralizer ℂ E) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  rfl

section
variable {R : Type*} [CStarAlgebra R] {s t : R}

def twoCols (s t : R) (i : Bool) := if i then t else s

theorem two_part (h : SplitPair s t) : IsoPartition (twoCols s t) := by
  constructor
  · rintro (_|_)
    · exact h.left
    · exact h.right
  · rintro (_|_) (_|_) hi
    · exact (hi rfl).elim
    · exact h.orth
    · exact split_rev h
    · exact (hi rfl).elim
  · simpa [Fintype.sum_bool,twoCols,add_comm] using h.total

theorem split_push {p a b c : R} (h : SplitPair s t) (hs : Commute p s)
    (ht : Commute p t) (hr : c*s = s*a) (hl : c*t = t*b)
    (ha : Commute p a) (hb : Commute p b) : Commute p c := by
  apply split_cancel h
  · rw [mul_assoc,hr,← mul_assoc,hs.eq,mul_assoc,ha.eq,← mul_assoc,← hr,mul_assoc,← hs.eq,mul_assoc]
  · rw [mul_assoc,hl,← mul_assoc,ht.eq,mul_assoc,hb.eq,← mul_assoc,← hl,mul_assoc,← ht.eq,mul_assoc]

end

variable {B : StarSubalgebra ℂ A} {τ : Rep A H} {E : Set (H →L[ℂ] H)}
    {s t Z : H →L[ℂ] H} {π ρ : Rep A H}

theorem combine_rep (h : SplitPair s t) (hs : s ∈ blocks B τ E) (ht : t ∈ blocks B τ E)
    (he : ExtendsOn B τ π) (hk : ExtendsOn B τ ρ)
    (hc : ∀ p ∈ E, ∀ a, Commute p (π a)) (hd : ∀ p ∈ E, ∀ a, Commute p (ρ a)) :
    ∃ σ : Rep A H, ExtendsOn B τ σ ∧ (∀ p ∈ E, ∀ a, Commute p (σ a)) ∧
      (∀ a, σ a * s = s * π a) ∧ ∀ a, σ a * t = t * ρ a := by
  let d (i : Bool) := if i then ρ else π
  let σ := sumRep (two_part h) d
  have hl (a) : σ a * s = s * π a :=
    diagonalSum_right (two_part h) (fun i => d i a) false
  have hr (a) : σ a * t = t * ρ a :=
    diagonalSum_right (two_part h) (fun i => d i a) true
  refine ⟨σ,?_,fun p hp a => split_push h ((blocks_iff.mp hs).2 p hp).1
    ((blocks_iff.mp ht).2 p hp).1 (hl a) (hr a) (hc p hp a) (hd p hp a),hl,hr⟩
  intro b hb
  apply sumRep_fixed
  · rintro (_|_)
    · exact he _ hb
    · exact hk _ hb
  · rintro (_|_)
    · exact commutant_iff.mp (blocks_iff.mp hs).1 _ ⟨b,hb,rfl⟩
    · exact commutant_iff.mp (blocks_iff.mp ht).1 _ ⟨b,hb,rfl⟩

theorem adapted_smul {x : H} (hx : Adapted B τ E Z x) (c : ℂ) :
    Adapted B τ E Z (c • x) := by
  obtain ⟨π,he,hc,F,hF,h⟩ := hx
  refine ⟨π,he,hc,F,hF,fun T ht hh => ?_⟩
  rw [evalSign,map_smul,map_smul,inner_smul_left,inner_smul_right,
    show ⟪Z x,T x⟫_ℂ = 0 from h T ht hh,mul_zero,mul_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {π σ : Rep A H} {F : Set (H →L[ℂ] H)} {s t : H →L[ℂ] H}

theorem intertwine_star (hi : ∀ a, σ a * s = s * π a) (a) :
    star s * σ a = π a * star s := by
  simpa only [star_mul,← map_star,star_star] using congrArg star (hi (star a))

def liftedCuts (s : H →L[ℂ] H) (F : Set (H →L[ℂ] H)) :=
  (fun p => s*p*star s) '' (insert 1 F)

theorem reduce_lift (hi : ∀ a, σ a * s = s * π a) (hs : star s*s = 1)
    (hf : ReducingFamily π F) : ReducingFamily σ (liftedCuts s F) := by
  have aux (p) (hp : p ∈ insert 1 F) :
      star p = p ∧ p*p = p ∧ (∀ a, Commute p (π a)) ∧ ∀ q ∈ insert 1 F, Commute p q := by
    rcases hp with rfl|hp
    · exact ⟨star_one _,one_mul _,fun _ => Commute.one_left _,fun _ _ => Commute.one_left _⟩
    refine ⟨(hf _ hp).1,(hf _ hp).2.1,(hf _ hp).2.2.1,?_⟩
    rintro _ (rfl|hq)
    · exact Commute.one_right _
    · exact (hf _ hp).2.2.2 _ hq
  have mul (p q : H →L[ℂ] H) : s*p*star s*(s*q*star s) = s*(p*q)*star s := by
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (star s) s,hs,mul_one,mul_assoc s p q]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,b,c,d⟩ := aux _ hp
  refine ⟨by rw [star_mul,star_mul,star_star,a,← mul_assoc],by rw [mul,b],?_,?_⟩
  · intro x
    show s*p*star s*σ x = σ x*(s*p*star s)
    rw [mul_assoc,intertwine_star hi,← mul_assoc,mul_assoc s p,(c x).eq,
      ← mul_assoc,← hi];simp only [mul_assoc]
  · rintro _ ⟨q,hq,rfl⟩
    exact (mul p q).trans (by rw [(d q hq).eq,← mul q p])

theorem reduce_union {G : Set (H →L[ℂ] H)} (ho : star s*t = 0) (ho' : star t*s = 0)
    (hf : ReducingFamily σ (liftedCuts s F)) (hg : ReducingFamily σ (liftedCuts t G)) :
    ReducingFamily σ (liftedCuts s F ∪ liftedCuts t G) := by
  have cross (p) (hp : p ∈ liftedCuts s F) (q) (hq : q ∈ liftedCuts t G) : Commute p q := by
    obtain ⟨a,_,rfl⟩ := hp
    obtain ⟨b,_,rfl⟩ := hq
    show s*a*star s*(t*b*star t) = t*b*star t*(s*a*star s)
    simp only [← mul_assoc,mul_assoc _ (star s) t,mul_assoc _ (star t) s,ho,ho',mul_zero,zero_mul]
  rintro p (hp|hp)
  · obtain ⟨a,b,c,d⟩ := hf p hp
    exact ⟨a,b,c,fun q hq => hq.elim (d q) (cross p hp q)⟩
  · obtain ⟨a,b,c,d⟩ := hg p hp
    exact ⟨a,b,c,fun q hq => hq.elim (fun hq => (cross q hq p hp).symm) (d q)⟩

theorem lifted_compress {T : H →L[ℂ] H} (hs : star s*s = 1)
    (hc : ∀ p ∈ liftedCuts s F, Commute T p) :
    T*s = s*(star s*T*s) ∧ ∀ q ∈ F, Commute (star s*T*s) q := by
  constructor
  · have he := (hc _ ⟨1,Or.inl rfl,rfl⟩).eq
    simp only [mul_one] at he
    rw [← mul_assoc,← mul_assoc,← he,mul_assoc,mul_assoc,hs,mul_one]
  · intro q hq
    have he := (hc _ ⟨q,Or.inr hq,rfl⟩).eq
    show star s*T*s*q = q*(star s*T*s)
    calc
      _ = star s*(T*(s*q*star s))*s := by simp only [mul_assoc,hs,mul_one]
      _ = _ := by rw [he,← mul_assoc,← mul_assoc,← mul_assoc,hs,one_mul];simp only [mul_assoc]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {s t : H →L[ℂ] H}

theorem adj_pair (u : H →L[ℂ] H) (x y : H) : ⟪u x,y⟫_ℂ = ⟪x,star u y⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right u x y).symm

theorem ortho_inner (hs : star s*s = 1) (ht : star t*t = 1) (ho : star s*t = 0)
    (x y a b : H) : ⟪s x+t y,s a+t b⟫_ℂ = ⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ := by
  have h' : star t*s = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star ho
  simp only [inner_add_left,inner_add_right,adj_pair s,adj_pair t,← mul_apply_eq_comp,hs,ht,
    ho,h',zero_apply,one_apply_eq_self,inner_zero_right,add_zero,zero_add]

theorem ortho_norm (hs : star s*s = 1) (ht : star t*t = 1) (ho : star s*t = 0)
    (x y : H) : ‖s x+t y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ),ortho_inner hs ht ho,map_add]

theorem adapted_join {B : StarSubalgebra ℂ A} {τ : Rep A H} {E : Set (H →L[ℂ] H)}
    {Z : H →L[ℂ] H} {x y : H} (hx : Adapted B τ E Z x) (hy : Adapted B τ E Z y)
    (hz : Z ∈ commutantAlgebra (commutantAlgebra (B.map τ)))
    (h : SplitPair s t) (hs : s ∈ blocks B τ E) (ht : t ∈ blocks B τ E) :
    Adapted B τ E Z (s x + t y) := by
  obtain ⟨π,hπ,hπ',F,hF,hx⟩ := hx
  obtain ⟨ρ,hρ,hρ',G,hG,hy⟩ := hy
  obtain ⟨σ,he,hc,hl,hr⟩ := combine_rep h hs ht hπ hρ hπ' hρ'
  refine ⟨σ,he,hc,_,reduce_union h.orth (split_rev h) (reduce_lift hl h.left hF)
    (reduce_lift hr h.right hG),?_⟩
  intro T hT hcom
  have hs' := (blocks_iff.mp hs).1
  have ht' := (blocks_iff.mp ht).1
  obtain ⟨a,b⟩ := lifted_compress (F := F) h.left (T := T) (fun _ hm => hcom _ (Or.inl hm))
  obtain ⟨c,d⟩ := lifted_compress (F := G) h.right (T := T) (fun _ hm => hcom _ (Or.inr hm))
  let R := commutantAlgebra (B.map τ)
  have ss : star s ∈ R := star_mem (show s ∈ R from hs')
  have tt : star t ∈ R := star_mem (show t ∈ R from ht')
  have hx' := hx _ (R.mul_mem (R.mul_mem ss hT) hs') b
  have hy' := hy _ (R.mul_mem (R.mul_mem tt hT) ht') d
  unfold evalSign at *
  rw [map_add,map_add,← mul_apply_eq_comp Z,← mul_apply_eq_comp Z t,
    (commutant_iff.mp hz _ hs').eq,(commutant_iff.mp hz _ ht').eq,
    ← mul_apply_eq_comp T,← mul_apply_eq_comp T t,a,c,mul_apply_eq_comp s,
    mul_apply_eq_comp t,mul_apply_eq_comp s,mul_apply_eq_comp t,
    ortho_inner h.left h.right h.orth,hx',hy',zero_add]

end PureSW
end