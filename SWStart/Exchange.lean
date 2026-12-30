import SWStart.Adapted

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {π τ : Rep A H} {u w : H →L[ℂ] H}

/-- The range projection of the difference of two isometric embeddings with orthogonal ranges. -/
theorem exchange_cut (hu : star u*u = 1) (hw : star w*w = 1) (ho : star u*w = 0)
    (h₁ : ∀ a, π a*u = u*τ a) (h₂ : ∀ a, π a*w = w*τ a) :
    ∃ F, ReducingFamily π F ∧ ∀ T : H →L[ℂ] H, (∀ q ∈ F, Commute T q) →
      star u*T*u = star w*T*w ∧ star u*T*w = star w*T*u := by
  let d := u-w
  have hor : star w*u = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star ho
  have hl : star d*u = 1 := by rw [show d = u-w from rfl,star_sub,sub_mul,hu,hor,sub_zero]
  have hr : star d*w = -1 := by rw [show d = u-w from rfl,star_sub,sub_mul,ho,hw,zero_sub]
  have hd : star d*d = 1+1 := by
    calc
      _ = star d*u - star d*w := mul_sub _ _ _
      _ = _ := by rw [hl,hr,sub_neg_eq_add]
  have hi (a) : π a*d = d*τ a := by unfold d; rw [mul_sub,h₁,h₂,sub_mul]
  let p := (2:ℂ)⁻¹ • (d*star d)
  have ps : star p = p := by simp [p,star_smul,star_mul]
  have pp : p*p = p := by
    unfold p
    rw [smul_mul_assoc,mul_smul_comm,← mul_assoc,mul_assoc d (star d),hd,mul_add,
      mul_one,add_mul,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have pc (a) : Commute p (π a) := by
    show p*π a = π a*p
    unfold p
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,intertwine_star hi,← mul_assoc,← hi,mul_assoc]
  refine ⟨{p},?_,?_⟩
  · rintro _ rfl
    exact ⟨ps,pp,pc,fun q hq => (show q = p from hq) ▸ Commute.refl _⟩
  intro T hc
  let r := 1-d*star d
  have rs : star r = r := by simp [r,star_mul]
  have ru : r*u = w := by unfold r; rw [sub_mul,one_mul,mul_assoc,hl,mul_one,sub_sub_cancel]
  have rw' : r*w = u := by unfold r; rw [sub_mul,one_mul,mul_assoc,hr,mul_neg,mul_one]; unfold d; abel
  have rc : T*r = r*T := by
    have h := (hc p rfl).eq
    unfold p at h
    rw [mul_smul_comm,smul_mul_assoc] at h
    unfold r
    rw [mul_sub,sub_mul 1 _ T,mul_one,one_mul,(smul_right_injective _ (by norm_num : (2:ℂ)⁻¹ ≠ 0)) h]
  have hs : star w = star u*r := by simpa only [star_mul,rs] using congrArg star ru.symm
  constructor
  · rw [hs,mul_assoc (star u) r,← rc,mul_assoc,mul_assoc,mul_assoc,rw']
  · rw [hs,mul_assoc (star u) r,← rc,mul_assoc,mul_assoc,mul_assoc,ru]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {Z a b u w : H →L[ℂ] H}

theorem matrix_entry (hs : star Z = Z) (hz : Z ∈ commutantAlgebra R)
    (hb : b ∈ commutantAlgebra R) (hu : u ∈ R) (hw : w ∈ R) {T : H →L[ℂ] H} (ht : T ∈ R)
    (a : H →L[ℂ] H) (x : H) :
    ⟪Z (u (a x)),T (w (b x))⟫_ℂ = ⟪x,(star a*Z*b) ((star u*T*w) x)⟫_ℂ := by
  have h : star u*T*w ∈ R := by
    have h' : star u ∈ R := star_mem hu
    exact R.mul_mem (R.mul_mem h' ht) hw
  rw [← mul_apply_eq_comp Z,(commutant_iff.mp hz _ hu).eq,mul_apply_eq_comp,
    adj_pair u,← mul_apply_eq_comp (star u),← mul_apply_eq_comp _ w,
    ← mul_apply_eq_comp _ b,← (commutant_iff.mp hb _ h).eq,
    adj_pair Z,hs,adj_pair a]
  simp only [mul_apply_eq_comp]

theorem exchange_zero (hs : star Z = Z) (hz : Z ∈ commutantAlgebra R)
    (ha : a ∈ commutantAlgebra R) (hb : b ∈ commutantAlgebra R)
    (hu : u ∈ R) (hw : w ∈ R) {T : H →L[ℂ] H} (ht : T ∈ R)
    (hd : star a*Z*a + star b*Z*b = 0) (hc : star a*Z*b + star b*Z*a = 0)
    (he : star u*T*u = star w*T*w) (he' : star u*T*w = star w*T*u) (x : H) :
    evalSign Z (u (a x)+w (b x)) T = 0 := by
  rw [evalSign,map_add,map_add,inner_add_left,inner_add_right,inner_add_right,
    matrix_entry hs hz ha hu hu ht,matrix_entry hs hz hb hu hw ht,
    matrix_entry hs hz ha hw hu ht,matrix_entry hs hz hb hw hw ht,he,he',
    eq_neg_of_add_eq_zero_left hd,eq_neg_of_add_eq_zero_left hc,
    neg_apply,neg_apply,inner_neg_right,inner_neg_right]
  abel

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {B : StarSubalgebra ℂ A} {τ : Rep A H} {m : ℕ} {v : Fin m → H →L[ℂ] H}
    {Z a b s t : H →L[ℂ] H}

def cuts (v : Fin m → H →L[ℂ] H) := range fun i => v i*star (v i)

theorem fixed_blocks (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ)) :
    ∃ π : Rep A H, ExtendsOn B τ π ∧ (∀ p ∈ cuts v, ∀ a, Commute p (π a)) ∧
      ∀ i a, π a*v i = v i*τ a := by
  refine ⟨sumRep hv (fun _ => τ),fun b hb => sumRep_fixed hv _ _ _ (fun _ => rfl)
    (fun i => commutant_iff.mp (hr i) _ ⟨b,hb,rfl⟩),?_,fun i a => diagonalSum_right hv _ i⟩
  rintro _ ⟨i,rfl⟩ a
  exact range_projection_commutes hv _ i a

theorem adapted_pair (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hZ : star Z = Z) (hz : Z ∈ commutantAlgebra (commutantAlgebra (B.map τ)))
    (h : SplitPair s t) (hs : s ∈ blocks B τ (cuts v)) (ht : t ∈ blocks B τ (cuts v))
    (ha : a ∈ commutantAlgebra (commutantAlgebra (B.map τ)))
    (hb : b ∈ commutantAlgebra (commutantAlgebra (B.map τ)))
    (hd : star a*Z*a + star b*Z*b = 0) (hc : star a*Z*b + star b*Z*a = 0)
    (i j : Fin m) (x : H) :
    Adapted B τ (cuts v) Z (s (v i (a x))+t (v j (b x))) := by
  obtain ⟨π,he,hp,hi⟩ := fixed_blocks hv hr
  obtain ⟨ρ,hρ,hp',hl,hr'⟩ := combine_rep h hs ht he he hp hp
  have hu : star (s*v i)*(s*v i) = 1 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star s),h.left,mul_one,hv.iso]
  have hw : star (t*v j)*(t*v j) = 1 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star t),h.right,mul_one,hv.iso]
  have ho : star (s*v i)*(t*v j) = 0 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star s),h.orth,mul_zero,zero_mul]
  obtain ⟨F,hF,hc'⟩ := exchange_cut (π := ρ) (τ := τ) hu hw ho
    (fun c => by rw [← mul_assoc,hl,mul_assoc,hi,← mul_assoc])
    (fun c => by rw [← mul_assoc,hr',mul_assoc,hi,← mul_assoc])
  refine ⟨ρ,hρ,hp',F,hF,fun T hT hq => ?_⟩
  let R := commutantAlgebra (B.map τ)
  exact exchange_zero hZ hz ha hb (show s*v i ∈ R from R.mul_mem (blocks_iff.mp hs).1 (hr i))
    (show t*v j ∈ R from R.mul_mem (blocks_iff.mp ht).1 (hr j)) hT hd hc
    (hc' T hq).1 (hc' T hq).2 x

end PureSW
end