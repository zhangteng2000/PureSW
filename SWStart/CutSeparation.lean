import SWStart.PairSlices

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y p q : H →L[ℂ] H} {s t : ℝ} {x y : H}
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem projection_mass_diff (hp : star p = p) (hi : p*p = p)
    (hq : star q = q) (he : q*q = q) (hc : Commute p q) (x : H) :
    dist (p x) (q x) ^ 2 = ‖p x‖^2 - ‖q x‖^2 + 2*‖(1-p) (q x)‖^2 := by
  have h : ⟪q x,p (q x)⟫_ℂ = ⟪p x,q x⟫_ℂ := by
    rw [adj_pair,adj_pair p,hq,hp,← mul_apply_eq_comp,← hc.eq,mul_apply_eq_comp,
      ← mul_apply_eq_comp q,he]
  have h' : ‖(1-p) (q x)‖^2 = ‖q x‖^2 - RCLike.re ⟪p x,q x⟫_ℂ := by
    rw [← qv_proj (show star (1-p) = 1-p from by rw [star_sub,star_one,hp])
      (show (1-p)*(1-p) = 1-p from by
        rw [sub_mul,mul_sub p,one_mul,mul_one,hi,sub_self,sub_zero]),
      qv_sub,qv_one,qv,h]
  rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),h']
  ring

theorem SliceAt.mass (hp : SliceAt X s p) (hq : SliceAt Y t q)
    (hx : star X = X) (hy : star Y = Y) (hc : Commute X Y)
    (hst : s < t) {δ : ℝ} (hδ : 0 < δ)
    (h : dist (X x) (Y x) < (t-s)*(δ/2)) (hf : δ ≤ dist (p x) (q x)) :
    ‖q x‖^2 + δ^2/2 ≤ ‖p x‖^2 := by
  have hm := (mul_lt_mul_iff_right₀ (sub_pos.mpr hst)).mp
    ((hp.interval hq hx hy hc hst x).trans_lt h)
  have he := (hq.other_comm (hp.other_comm hc hy).symm hp.self).symm
  have hn := (sq_le_sq₀ hδ.le dist_nonneg).mpr hf
  rw [projection_mass_diff hp.self hp.idem hq.self hq.idem he] at hn
  linarith only [hn,(sq_le_sq₀ (norm_nonneg _) (half_pos hδ).le).mpr hm.le]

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

theorem slice_induction (n : ℕ) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hx : star X = X) (hy : star Y = Y) (hn : ‖X‖ ≤ 1) (hm : ‖Y‖ ≤ 1)
    (hc : Commute X Y) (he : dist (X x) (Y x) < h*(δ/2))
    (hg : ∀ s t p q, SliceAt X s p → SliceAt Y t q → δ ≤ dist (p x) (q x))
    (hs : 0 ≤ s) (hs' : s + n*h ≤ 1/8) (hp : SliceAt X s p) :
    n*(δ^2/2) ≤ ‖p x‖^2 := by
  induction n generalizing X Y s p with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hs' ⊢
    have ht : s+h ≤ 1/8 := by linarith [show 0 ≤ (n:ℝ)*h by positivity]
    obtain ⟨q,hq⟩ := slice_exists hy hm (add_nonneg hs hh.le) ht
    have h₀ := hp.mass hq hx hy hc (by linarith) hδ (x := x)
      (by rwa [add_sub_cancel_left]) (hg _ _ _ _ hp hq)
    have h₁ : (n:ℝ)*(δ^2/2) ≤ ‖q x‖^2 := by
      apply ih hy hx hm hn hc.symm (by rwa [dist_comm]) _ (add_nonneg hs hh.le)
        (by linarith only [hs']) hq
      intro t s q p hq hp
      rw [dist_comm]
      exact hg _ _ _ _ hp hq
    linarith only [h₀,h₁]

theorem close_slices (hx : star X = X) (hy : star Y = Y) (hn : ‖X‖ ≤ 1)
    (hm : ‖Y‖ ≤ 1) (hc : Commute X Y) (hx' : ‖x‖ = 1)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {n : ℕ}
    (h₁ : (n : ℝ)*h ≤ 1/8) (h₂ : 1 < (n : ℝ)*(δ^2/2))
    (he : dist (X x) (Y x) < h*(δ/2)) :
    ∃ s t p q, SliceAt X s p ∧ SliceAt Y t q ∧ dist (p x) (q x) < δ := by
  by_contra! hg
  obtain ⟨p,hp⟩ := slice_exists (t := 0) hx hn le_rfl (by norm_num)
  have h₀ := slice_induction n hh hδ hx hy hn hm hc he hg le_rfl (by simpa using h₁) hp
  have h₃ : ‖p x‖ ≤ 1 := (p.le_opNorm x).trans (by rw [hx',mul_one]; exact hp.contract)
  exact (not_le.mpr h₂) (h₀.trans (by nlinarith [norm_nonneg (p x)]))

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

def sliceTail (X p : H →L[ℂ] H) : H →L[ℂ] H :=
  (4/3 : ℂ) • (X - (1/2 : ℂ) • (p+p-1))

theorem SliceAt.tail (hp : SliceAt X t p) (hs : star X = X) (hX : X ∈ R)
    (hm : p ∈ R) :
    sliceTail X p ∈ R ∧ star (sliceTail X p) = sliceTail X p ∧ ‖sliceTail X p‖ ≤ 1 := by
  unfold sliceTail
  refine ⟨R.smul_mem (R.sub_mem hX (R.smul_mem (R.sub_mem (R.add_mem hm hm) R.one_mem) _)) _,?_,?_⟩
  · simp [star_smul,star_add,star_sub,hs,hp.self]
  · have h := hp.approx
    rw [← Complex.coe_smul] at h
    push_cast at h
    rw [norm_smul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
    linarith only [h]

omit [CompleteSpace H] in
theorem sliceTail_dist (X Y p q : H →L[ℂ] H) (x : H) :
    dist (sliceTail X p x) (sliceTail Y q x) = (4/3:ℝ)*‖(X x-Y x)-(p x-q x)‖ := by
  rw [dist_eq_norm,sliceTail,sliceTail,smul_apply,smul_apply,← smul_sub,
    norm_smul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  simp only [sub_apply,add_apply,one_apply_eq_self,smul_apply]
  congr 2
  module

omit [CompleteSpace H] in
theorem sliceTail_close {δ : ℝ} (h : dist (X x) (Y x) < δ/4)
    (h' : dist (p x) (q x) < δ/4) : dist (sliceTail X p x) (sliceTail Y q x) < δ := by
  rw [sliceTail_dist]
  rw [dist_eq_norm] at h h'
  linarith only [dist_nonneg (x := X x) (y := Y x),h,h',norm_sub_le (X x-Y x) (p x-q x),
    norm_nonneg (X x-Y x)]

omit [CompleteSpace H] in
theorem sliceTail_separate {k ε : ℝ} (h : k < dist (X x) (Y x))
    (he : 8*ε ≤ k) (h' : dist (p x) (q x) ≤ ε) :
    k + ε < dist (sliceTail X p x) (sliceTail Y q x) := by
  rw [sliceTail_dist]
  rw [dist_eq_norm] at h h'
  have ht : ‖X x-Y x‖ ≤ ‖X x-Y x-(p x-q x)‖ + ‖p x-q x‖ :=
    by simpa only [dist_zero_right,dist_eq_norm,sub_zero] using
      dist_triangle (X x-Y x) (p x-q x) 0
  linarith only [he,h,h',ht,norm_nonneg (p x-q x)]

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

variable {z : H} {k ε : ℝ}

def PairDisplacement (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x z : H) (k : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ X ∈ R, star X = X ∧ ‖X‖ ≤ 1 ∧ ∃ Y ∈ commutantAlgebra R,
      star Y = Y ∧ ‖Y‖ ≤ 1 ∧ dist (X x) (Y x) < b ∧ k < dist (X z) (Y z)

def ProjDisplacement (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x z : H) (k : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ p ∈ R, star p = p ∧ p*p = p ∧ ∃ q ∈ commutantAlgebra R,
      star q = q ∧ q*q = q ∧ dist (p x) (q x) < b ∧ k < dist (p z) (q z)

theorem SliceAt.mem {S : Set (H →L[ℂ] H)} (hp : SliceAt X s p)
    (hx : X ∈ StarSubalgebra.centralizer ℂ S) : p ∈ StarSubalgebra.centralizer ℂ S := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  obtain ⟨h,h'⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).mp hx _ ha
  exact ⟨(hp.comm _ h.symm h'.symm).symm,
    (hp.comm _ h'.symm (by rw [star_star]; exact h.symm)).symm⟩

theorem pair_displacement_step {S : Set (H →L[ℂ] H)}
    (hx : ‖x‖ = 1) (hk : 8*ε ≤ k)
    (h : PairDisplacement (StarSubalgebra.centralizer ℂ S) x z k)
    (hf : ¬ ProjDisplacement (StarSubalgebra.centralizer ℂ S) x z ε) :
    PairDisplacement (StarSubalgebra.centralizer ℂ S) x z (k+ε) := by
  let M := StarSubalgebra.centralizer ℂ S
  intro b hb
  unfold ProjDisplacement at hf
  push Not at hf
  obtain ⟨b',hb',h'⟩ := hf
  let δ := min b' (b/4)
  have hδ : 0 < δ := lt_min hb' (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ^2/2))
  have he : 1 < (n : ℝ)*(δ^2/2) := (div_lt_iff₀ (by positivity : 0 < δ^2/2)).mp hn
  let r := 1/8 / ((n:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hu : (n:ℝ)*r ≤ 1/8 := by
    have e : ((n:ℝ)+1)*r = 1/8 := mul_div_cancel₀ _ (by positivity)
    linarith only [hr,e]
  obtain ⟨X,hX,hX',hl,Y,hY,hY',hm,hy,hz⟩ :=
    h _ (lt_min (show 0 < b/4 by positivity) (mul_pos hr (half_pos hδ)))
  obtain ⟨s,t,p,q,hp,hq,hclose⟩ := close_slices hX' hY' hl hm
    (commutant_iff.mp hY X hX).symm hx hr hδ hu he (lt_min_iff.mp hy).2
  have hp' : p ∈ M := hp.mem hX
  have hq' : q ∈ commutantAlgebra M := hq.mem (S := (M : Set (H →L[ℂ] H))) hY
  have hqz := h' p hp' hp.self hp.idem q hq' hq.self hq.idem
    (hclose.trans_le (min_le_left _ _))
  obtain ⟨a,c,e⟩ := hp.tail hX' hX hp'
  obtain ⟨a',c',e'⟩ := hq.tail hY' hY hq'
  exact ⟨_,a,c,e,_,a',c',e',sliceTail_close (lt_min_iff.mp hy).1
    (hclose.trans_le (min_le_right _ _)),sliceTail_separate hz hk hqz⟩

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

variable {z : H} {k ε : ℝ}

theorem proj_of_pair {S : Set (H →L[ℂ] H)} (hx : ‖x‖ = 1) (hε : 0 < ε)
    (h : PairDisplacement (StarSubalgebra.centralizer ℂ S) x z (8*ε)) :
    ProjDisplacement (StarSubalgebra.centralizer ℂ S) x z ε := by
  by_contra hf
  have hg (n : ℕ) : PairDisplacement (StarSubalgebra.centralizer ℂ S) x z (8*ε+n*ε) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact pair_displacement_step hx (le_add_of_nonneg_right (by positivity)) ih hf
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖z‖/ε)
  obtain ⟨X,_,_,hX,Y,_,_,hY,_,hz⟩ := hg n 1 one_pos
  have hb : dist (X z) (Y z) ≤ ‖z‖ + ‖z‖ := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      ((X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hX))
      ((Y.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hY)))
  linarith only [hb,hz,hε,(div_lt_iff₀ hε).mp hn]

theorem pair_cut_error (hx : ‖x‖ = 1) (hs : star p = p)
    (hq : q ∈ commutantAlgebra R) (hq' : star q = q)
    {a : H →L[ℂ] H} (ha : a ∈ R) :
    ‖⟪x,(p*a) x⟫_ℂ - ⟪x,(a*p) x⟫_ℂ‖ ≤ 2*‖a‖*dist (q x) (p x) := by
  apply signal_bound hx hs
  rw [adj_pair,hq',← mul_apply_eq_comp,(commutant_iff.mp hq _ ha).eq,mul_apply_eq_comp]

end PureSW
end