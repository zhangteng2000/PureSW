import SWStart.NearMeans

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

variable {u v : H →L[ℂ] H}

theorem unit_distance {u : H →L[ℂ] H} (h : u ∈ unitary (H →L[ℂ] H)) (x y : H) :
    dist (u x) (u y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact iso_norm_apply h.1 _

theorem paired_distances (hu : u ∈ unitary (H →L[ℂ] H))
    (hv : v ∈ unitary (H →L[ℂ] H)) (hc : Commute u v) (x : H) :
    dist (u x) (star v x) = dist ((u*v) x) x ∧
    dist (star u x) (v x) = dist ((u*v) x) x := by
  constructor
  · rw [← unit_distance hv,← mul_apply_eq_comp v,← hc.eq,
      ← mul_apply_eq_comp v,hv.2,one_apply_eq_self]
  · rw [← unit_distance hu,← mul_apply_eq_comp u,hu.2,one_apply_eq_self,
      ← mul_apply_eq_comp,dist_comm]

def halfSum (u : H →L[ℂ] H) := (1/2 : ℂ) • (u+star u)

theorem halfSum_props (hu : u ∈ unitary (H →L[ℂ] H)) (hr : u ∈ R) :
    halfSum u ∈ R ∧ star (halfSum u) = halfSum u ∧ ‖halfSum u‖ ≤ 1 := by
  refine ⟨R.smul_mem (R.add_mem hr (show star u ∈ R from star_mem hr)) _,?_,?_⟩
  · simp [halfSum,star_smul,star_add,add_comm]
  · have hv : ‖u‖ ≤ 1 := u.opNorm_le_bound zero_le_one
      (fun _ => by rw [unitary_preserves_norm hu,one_mul])
    rw [halfSum,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith only [norm_add_le u (star u),norm_star u,hv]

theorem halfSum_le (h : dist (star u x) (star v x) = dist (u x) (v x)) :
    dist (halfSum u x) (halfSum v x) ≤ dist (u x) (v x) := by
  rw [halfSum,halfSum,smul_apply,smul_apply,add_apply,add_apply,dist_eq_norm,← smul_sub,
    show u x+star u x-(v x+star v x) = (u x-v x)+(star u x-star v x) by abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat,dist_eq_norm]
  rw [dist_eq_norm,dist_eq_norm] at h
  linarith only [h,norm_add_le (u x-v x) (star u x-star v x)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

variable {u v : H →L[ℂ] H}

theorem im_unitary (h : u ∈ unitary (H →L[ℂ] H)) :
    Complex.I • u ∈ unitary (H →L[ℂ] H) := by
  constructor <;> simp [star_smul,h.1,h.2,smul_smul]

theorem parts_recover (u : H →L[ℂ] H) :
    halfSum u - Complex.I • (halfSum (Complex.I • u)) = u := by
  simp only [halfSum,star_smul,Complex.star_def,Complex.conj_I]
  rw [smul_add,smul_add,smul_add]
  simp only [smul_smul]
  have h₁ : Complex.I * ((1/2:ℂ)*Complex.I) = -(1/2:ℂ) := by
    rw [← mul_assoc,mul_comm Complex.I,mul_assoc,Complex.I_mul_I]; ring
  rw [mul_neg, mul_neg,h₁]
  module

theorem parts_le (u v : H →L[ℂ] H) (x : H) :
    dist (u x) (v x) ≤ dist (halfSum u x) (halfSum v x) +
      dist (halfSum (Complex.I • u) x) (halfSum (Complex.I • v) x) := by
  conv_lhs => rw [← parts_recover u,← parts_recover v,sub_apply,sub_apply,smul_apply,smul_apply]
  apply (dist_sub_sub_le _ _ _ _).trans
  rw [dist_eq_norm (Complex.I • _),← smul_sub,norm_smul,Complex.norm_I,one_mul,
    ← dist_eq_norm]

set_option maxHeartbeats 900000 in
theorem selfadj_pair {w t' : ℝ} {z : H}
    (ha : ∃ U ∈ PairedActions R, dist (U x) x < t' ∧ w < dist (U z) z) :
    ∃ X ∈ R, star X = X ∧ ‖X‖ ≤ 1 ∧ ∃ Y ∈ commutantAlgebra R,
      star Y = Y ∧ ‖Y‖ ≤ 1 ∧ dist (X x) (Y x) < t' ∧ w/2 < dist (X z) (Y z) := by
  obtain ⟨_,⟨u,hr,hu,v,hc,hv,rfl⟩,hx,hz⟩ := ha
  have hcom := (commutant_iff.mp hc _ hr).symm
  obtain ⟨hd,hs⟩ := paired_distances hu hv hcom x
  rw [← hd] at hx
  rw [← (paired_distances hu hv hcom z).1] at hz
  have he : dist (star u x) (star (star v) x) = dist (u x) (star v x) := by
    rw [star_star,hs,hd]
  have h₁ := (halfSum_le he).trans_lt hx
  have h₂ : dist (halfSum (Complex.I • u) x) (halfSum (Complex.I • star v) x) < t' := by
    have h : dist ((Complex.I • u) x) ((Complex.I • star v) x) = dist (u x) (star v x) := by
      rw [smul_apply,smul_apply,dist_eq_norm,← smul_sub,norm_smul,Complex.norm_I,one_mul,dist_eq_norm]
    refine lt_of_le_of_lt (halfSum_le ?_) (h.trans_lt hx)
    rw [star_smul,star_smul,h,smul_apply,smul_apply,dist_eq_norm,← smul_sub,
      norm_smul,norm_star,Complex.norm_I,one_mul,← dist_eq_norm,he]
  have hv' : star v ∈ commutantAlgebra R := star_mem hc
  by_cases h : w/2 < dist (halfSum u z) (halfSum (star v) z)
  · obtain ⟨a,b,c⟩ := halfSum_props hu hr
    obtain ⟨e,f,g⟩ := halfSum_props (R := commutantAlgebra R) (u := star v) (star_unitary_mem hv) hv'
    exact ⟨_,a,b,c,_,e,f,g,h₁,h⟩
  · obtain ⟨a,b,c⟩ := halfSum_props (im_unitary hu) (R.smul_mem hr _)
    obtain ⟨e,f,g⟩ := halfSum_props (R := commutantAlgebra R) (u := Complex.I • star v) (im_unitary (star_unitary_mem hv))
      ((commutantAlgebra R).smul_mem hv' _)
    exact ⟨_,a,b,c,_,e,f,g,h₂,by linarith only [h,hz,parts_le u (star v) z]⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y p q : H →L[ℂ] H} {s t : ℝ} {x y : H}
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

/-- Spectral truncation needs only quadratic form estimates on the upper and lower spectral subspaces and an operator norm estimate. -/
structure SliceAt (X : H →L[ℂ] H) (t : ℝ) (p : H →L[ℂ] H) : Prop where
  self : star p = p
  idem : p*p = p
  comm : ∀ a, Commute X a → Commute X (star a) → Commute p a
  high : ∀ z : H, p z = z → t * ‖z‖^2 ≤ qv X z
  low : ∀ z : H, p z = 0 → qv X z ≤ t * ‖z‖^2
  approx : ‖X - (1/2:ℝ) • (p+p-1)‖ ≤ 3/4

theorem shifted_half (hX : ‖X‖ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/8)
    {U : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H))
    (h : ‖X-t • 1 - (‖X-t • 1‖/2) • U‖ ≤ ‖X-t • 1‖/2) :
    ‖X - (1/2:ℝ) • U‖ ≤ 3/4 := by
  let L := X-t • 1
  have he : ‖(t • (1 : H →L[ℂ] H))‖ ≤ 1/8 := by
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_right ht ((1 : H →L[ℂ] H).opNorm_le_bound zero_le_one (fun v => by simp))).trans ht'
  have hU : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one
    (fun _ => by rw [unitary_preserves_norm hu,one_mul])
  have hn : ‖L‖ ≤ 9/8 := (norm_sub_le _ _).trans (by linarith only [hX,he])
  let r := ‖L‖/2
  have hd : ‖(r-1/2) • U‖ ≤ |r-1/2| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hU
  have hm : r + |r-1/2| ≤ 5/8 := by
    unfold r
    rcases le_total (‖L‖/2) (1/2) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]; linarith
  have h' : ‖L-r • U‖ ≤ r := h
  rw [show X-(1/2:ℝ) • U = L-r • U+(r-1/2) • U+t • 1 by
    unfold L; rw [sub_smul]; abel]
  apply (norm_add_le _ _).trans
  linarith only [norm_add_le (L-r • U) ((r-1/2) • U),h',hd,hm,he]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y p q : H →L[ℂ] H} {s t : ℝ} {x y : H}
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem slice_exists (hs' : star X = X) (hn : ‖X‖ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/8) :
    ∃ p, SliceAt X t p := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let S := X - t • 1
  have hs : IsSelfAdjoint S := by
    unfold S IsSelfAdjoint
    rw [star_sub,hs',star_smul,star_trivial,star_one]
  obtain ⟨p,hp,hi,hpos,hneg,hc⟩ := support_for_sign S
  let U := p+p-1
  have ha : star U = U := by simp only [U,star_sub,star_add,star_one,hp]
  have hu : U*U = 1 := by
    simp only [U,sub_mul,add_mul,mul_sub,mul_add,mul_one,one_mul,hi]
    abel
  have hU : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [ha,hu],by rw [ha,hu]⟩
  have he : U * S = S⁺ + S⁻ := by
    calc
      U*S = U * (S⁺ - S⁻) := by rw [CFC.posPart_sub_negPart S hs]
      _ = S⁺ + S⁻ := by
        simp only [U,sub_mul,add_mul,mul_sub,one_mul,hpos,hneg]
        abel
  have hps : 0 ≤ U*S := he.symm ▸ add_nonneg (CFC.posPart_nonneg S) (CFC.negPart_nonneg S)

  have hh := half_radius (U*S) hps.isSelfAdjoint
    (fun _ h => spectrum_nonneg_of_nonneg hps h)
  rw [CStarRing.norm_mem_unitary_mul S hU] at hh
  have hh' : ‖S - (‖S‖/2) • U‖ ≤ ‖S‖/2 := by
    rw [← CStarRing.norm_mem_unitary_mul _ hU,mul_sub,mul_smul_comm,hu]
    exact hh

  have hq (T : H →L[ℂ] H) (h : 0 ≤ T) (z : H) : 0 ≤ qv T z := by
    have h' := qv_squares (CFC.sqrt T) z
    rwa [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ h] at h'
  have hf (a) (ha : Commute X a) : Commute S a :=
    ha.sub_left ((Commute.one_left _).smul_left t)
  refine ⟨p,hp,hi,fun a h h' => hc a (hf _ h) (hf _ h'),?_,?_,
    shifted_half hn ht ht' hU hh'⟩
  · intro z hz
    have e : p*S = S⁺ := by
      calc
        _ = p*(S⁺-S⁻) := by rw [CFC.posPart_sub_negPart S hs]
        _ = S⁺ := by rw [mul_sub,hpos,hneg,sub_zero]
    have h := hq _ (CFC.posPart_nonneg S) z
    rw [← e] at h
    have he' : qv (p*S) z = qv S z := by
      unfold qv
      rw [mul_apply_eq_comp,← show ⟪p z,S z⟫_ℂ = ⟪z,p (S z)⟫_ℂ by rw [adj_pair,hp],hz]
    rw [he',show S = X-t • 1 from rfl,qv_sub,qv_smul,qv_one] at h
    exact sub_nonneg.mp h
  · intro z hz
    have h := hq _ hps z
    have he' : qv (U*S) z = -(qv S z) := by
      have h' : U z = -z := by simp [U,hz]
      unfold qv
      rw [mul_apply_eq_comp,← show ⟪U z,S z⟫_ℂ = ⟪z,U (S z)⟫_ℂ by rw [adj_pair,ha],
        h',inner_neg_left,map_neg]
    rw [he',show S = X-t • 1 from rfl,qv_sub,qv_smul,qv_one] at h
    linarith only [h]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y p q : H →L[ℂ] H} {s t : ℝ} {x y : H}
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem SliceAt.contract (h : SliceAt X t p) : ‖p‖ ≤ 1 :=
  projection_contracts h.self h.idem

theorem SliceAt.self_comm (h : SliceAt X t p) (hs : star X = X) : Commute p X :=
  h.comm _ (.refl _) (by rw [hs])

theorem SliceAt.other_comm (h : SliceAt X t p) (hc : Commute X Y) (hy : star Y = Y) :
    Commute p Y := h.comm _ hc (by rwa [hy])

theorem SliceAt.interval (hp : SliceAt X s p) (hq : SliceAt Y t q)
    (hx : star X = X) (hy : star Y = Y) (hc : Commute X Y) (_hst : s < t)
    (x : H) :
    (t-s)*‖(1-p) (q x)‖ ≤ dist (X x) (Y x) := by
  let z := (1-p) (q x)
  have he := (hq.other_comm (hp.other_comm hc hy).symm hp.self)
  have hz : p z = 0 := by
    unfold z
    rw [← mul_apply_eq_comp,mul_sub,mul_one,hp.idem,sub_self,zero_apply]
  have hz' : q z = z := by
    have h := (Commute.one_right q).sub_right he
    unfold z
    rw [← mul_apply_eq_comp,h.eq,mul_apply_eq_comp,← mul_apply_eq_comp q,hq.idem]
  have hn : ‖1-p‖ ≤ 1 := projection_contracts
    (by rw [star_sub,star_one,hp.self]) (by rw [sub_mul,mul_sub p,one_mul,mul_one,hp.idem,sub_self,sub_zero])
  have hu : (Y-X) z = (1-p) (q ((Y-X) x)) := by
    have h₁ := (Commute.one_left (Y-X)).sub_left
      ((hp.other_comm hc hy).sub_right (hp.self_comm hx))
    have h₂ := (hq.self_comm hy).sub_right (hq.other_comm hc.symm hx)
    unfold z
    rw [← mul_apply_eq_comp,← h₁.eq,mul_apply_eq_comp,
      ← mul_apply_eq_comp (Y-X),← h₂.eq,mul_apply_eq_comp]
  have hle : ‖(Y-X) z‖ ≤ dist (X x) (Y x) := by
    rw [hu,dist_comm,dist_eq_norm,← sub_apply]
    exact ((1-p).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans
      ((q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hq.contract)))
  change (t-s)*‖z‖ ≤ _
  by_cases h : ‖z‖ = 0
  · rw [h,mul_zero]; exact dist_nonneg
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm h))
  have ha : (t-s)*‖z‖*‖z‖ ≤ qv (Y-X) z := by
    rw [qv_sub]
    linarith only [hp.low z hz,hq.high z hz']
  exact ha.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))))

end PureSW
end