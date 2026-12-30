import SWStart.PositiveSlice

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {Z : H →L[ℂ] H}
    {m : ℕ} {Y : Fin m → H →L[ℂ] H}

def Side (R : StarSubalgebra ℂ (H →L[ℂ] H)) (Z : H →L[ℂ] H)
    (Y : Fin m → H →L[ℂ] H) : Set ℝ :=
  {l | ∃ i, ∃ p ∈ commutantAlgebra R, star p = p ∧ p*p = p ∧ p ≠ 0 ∧
    ∃ a ∈ commutantAlgebra R, a*p = a ∧ star a*Z*a = p ∧
    ∃ r : ℝ, l < r ∧ ∀ y, r * ‖p y‖^2 ≤ qv (Y i) (a y)}

theorem side_open : IsOpen (Side R Z Y) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro l ⟨i,p,hp,h₁,h₂,h₃,a,ha,ha',he,r,h,hb⟩
  exact mem_of_superset (Iio_mem_nhds h)
    fun k hk => ⟨i,p,hp,h₁,h₂,h₃,a,ha,ha',he,r,hk,hb⟩

theorem side_start (i : Fin m) {p : H →L[ℂ] H} (hp : p ∈ commutantAlgebra R)
    (hs : star p = p) (hi : p*p = p) (hn : p ≠ 0) (hz : Z*p = p) :
    (Side R Z Y).Nonempty := by
  refine ⟨-‖Y i‖-1,i,p,hp,hs,hi,hn,p,hp,hi,by rw [hs,mul_assoc,hz,hi],
    -‖Y i‖,by linarith,fun x => ?_⟩
  rw [neg_mul]
  exact (abs_le.mp (qv_abs (Y i) (p x))).1

theorem side_slice (hZ : Z ∈ commutantAlgebra R) (hs : star Z = Z)
    (hu : star Z*Z = 1) {r : H →L[ℂ] H} (hm : r ∈ commutantAlgebra R)
    (hr : star r = r) {i : Fin m} {l δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ y, δ*‖r y‖^2 ≤ qv (Y i-l • Z) (r y))
    {x : H} (hx : 0 < qv (r*Z*r) x) : l ∈ Side R Z Y := by
  let P := commutantAlgebra R
  have h : r*Z*r ∈ commutantAlgebra R := P.mul_mem (P.mul_mem hm hZ) hm
  obtain ⟨p,hp,hps,hpi,hpn,_,a,ha,ha',he⟩ :=
    positive_slice h (by rw [star_mul,star_mul,hr,hs,mul_assoc]) hx
  have he' : star (r*a)*Z*(r*a) = p := by
    rw [star_mul,hr,← he]; simp only [mul_assoc]
  refine ⟨i,p,hp,hps,hpi,hpn,r*a,P.mul_mem hm ha,by rw [mul_assoc,ha'],he',
    l+δ,lt_add_of_pos_right l hδ,fun y => ?_⟩
  have hq : qv Z (r (a y)) = ‖p y‖^2 := by
    rw [← qv_proj hps hpi,← he',qv_pull,mul_apply_eq_comp]
  have hle : ‖p y‖^2 ≤ ‖r (a y)‖^2 := by
    rw [← hq]
    apply (Complex.re_le_norm _).trans
    exact (norm_inner_le_norm _ _).trans_eq (by rw [iso_norm_apply hu,sq])
  have h' := hb (a y)
  rw [qv_sub,qv_smul,hq] at h'
  rw [mul_apply_eq_comp,add_mul]
  linarith only [h',mul_le_mul_of_nonneg_left hle hδ.le]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {Z p q a b : H →L[ℂ] H}

theorem connecting_element (hf : FactorImage (commutantAlgebra R))
    (hp : p ∈ commutantAlgebra R) (hp' : p*p = p) (hn : p ≠ 0)
    (hq : q ∈ commutantAlgebra R) (hq' : q*q = q) (hm : q ≠ 0)
    {X : H →L[ℂ] H} (hx : X ∈ commutantAlgebra R) (hx₁ : p*X = X) (hx₂ : X*q = X) :
    ∃ T ∈ commutantAlgebra R, T ≠ 0 ∧ p*T = T ∧ T*q = T ∧ (X = 0 ∨ X = T) := by
  by_cases h : X = 0
  · let P := commutantAlgebra R
    have he : ∃ d ∈ P, p*d*q ≠ 0 := by
      by_contra! hh
      exact hn (full_support hf (fun _ hh' => hh' _ hq) hm hh)
    obtain ⟨d,hd,he⟩ := he
    exact ⟨_,P.mul_mem (P.mul_mem hp hd) hq,he,by rw [← mul_assoc,← mul_assoc,hp'],
      by rw [mul_assoc,hq'],Or.inl h⟩
  exact ⟨X,hx,h,hx₁,hx₂,Or.inr rfl⟩

theorem matching_roots (hf : FactorImage (commutantAlgebra R)) (hs : star Z = Z)
    (hz : Z ∈ commutantAlgebra R)
    (hp : p ∈ commutantAlgebra R) (hp' : p*p = p) (hn : p ≠ 0)
    (hq : q ∈ commutantAlgebra R) (hq' : q*q = q) (hm : q ≠ 0)
    (ha : a ∈ commutantAlgebra R) (ha' : a*p = a) (hps : star p = p)
    (hb : b ∈ commutantAlgebra R) (hb' : b*q = b) (hqs : star q = q) :
    ∃ T ∈ commutantAlgebra R, ∃ S ∈ commutantAlgebra R,
      T ≠ 0 ∧ p*T = T ∧ star S*q*S = star T*T ∧
      star T*(star a*Z*b)*S + star S*(star b*Z*a)*T = 0 := by
  let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
  let P := commutantAlgebra R
  have ha₁ : p*star a = star a := by simpa only [star_mul,hps] using congrArg star ha'
  have hxa : star a ∈ P := star_mem ha
  obtain ⟨T,ht,htn,hpt,htq,hx⟩ := connecting_element hf hp hp' hn hq hq' hm
    (show star a*Z*b ∈ commutantAlgebra R from P.mul_mem (P.mul_mem hxa hz) hb)
    (by rw [← mul_assoc,← mul_assoc,ha₁]) (by rw [mul_assoc,hb'])
  let W := CFC.sqrt (star T*T)
  have hw : W*W = star T*T := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have hw' : star W = W := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hT : star T ∈ P := star_mem ht
  have hwP : W ∈ commutantAlgebra R := commutant_iff.mpr fun t hm' =>
    (commutant_iff.mp (show star T*T ∈ P from P.mul_mem hT ht) t hm').cfcₙ_nnreal NNReal.sqrt
  have hqt : q*star T = star T := by simpa only [star_mul,hqs] using congrArg star htq
  have hqw : Commute W q := by
    have hh : Commute (star T*T) q := by
      show star T*T*q = q*(star T*T)
      rw [mul_assoc,htq,← mul_assoc,hqt]
    exact hh.cfcₙ_nnreal NNReal.sqrt
  have hwq : q*W*W = star T*T := by rw [mul_assoc,hw,← mul_assoc,hqt]
  let S := Complex.I • W
  have hS : S ∈ P := P.toSubalgebra.toSubmodule.smul_mem _ hwP
  refine ⟨T,ht,S,hS,htn,hpt,?_,?_⟩
  · unfold S
    rw [star_smul,hw',smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
      Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul,hqw.eq,hwq]
  · have he : star b*Z*a = star (star a*Z*b) := by rw [star_mul,star_mul,star_star,hs,mul_assoc]
    rw [he]
    rcases hx with h|h
    · rw [h,star_zero,mul_zero,mul_zero,zero_mul,zero_mul,zero_add]
    · have hh : star T*T*W = W*star T*T := by rw [mul_assoc W,← hw,mul_assoc]
      unfold S
      rw [h,star_smul,hw',Complex.star_def,Complex.conj_I,mul_smul_comm,
        smul_mul_assoc,smul_mul_assoc,neg_smul,hh,add_neg_cancel]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {Z : H →L[ℂ] H}
    {m : ℕ} {Y : Fin m → H →L[ℂ] H}

def PairBound (R : StarSubalgebra ℂ (H →L[ℂ] H)) (Z : H →L[ℂ] H)
    (Y : Fin m → H →L[ℂ] H) : Prop :=
  ∀ i j, ∀ a ∈ commutantAlgebra R, ∀ b ∈ commutantAlgebra R,
    star a*Z*a + star b*Z*b = 0 → star a*Z*b + star b*Z*a = 0 →
    ∀ x, qv (Y i) (a x) + qv (Y j) (b x) ≤ 0

theorem side_disjoint (hf : FactorImage (commutantAlgebra R)) (hs : star Z = Z)
    (hz : Z ∈ commutantAlgebra R) (hd : PairBound R Z Y)
    {l : ℝ} (hl : l ∈ Side R Z Y) (hl' : -l ∈ Side R (-Z) Y) : False := by
  obtain ⟨i,p,hp,hps,hp',hn,a,ha,ha',hea,r,hr,hra⟩ := hl
  obtain ⟨j,q,hq,hqs,hq',hm,b,hb,hb',heb,s,hs',hsb⟩ := hl'
  obtain ⟨T,ht,S,hu,htn,hpt,he,he'⟩ := matching_roots hf hs hz hp hp' hn hq hq' hm ha ha' hps hb hb' hqs
  let P := commutantAlgebra R
  have hd₁ : star (a*T)*Z*(a*T) + star (b*S)*Z*(b*S) = 0 := by
    rw [mul_neg,neg_mul] at heb
    have hbz : star b*Z*b = -q := neg_eq_iff_eq_neg.mp heb
    calc
      _ = star T*(star a*Z*a)*T + star S*(star b*Z*b)*S := by simp only [star_mul,mul_assoc]
      _ = 0 := by rw [hea,hbz,mul_neg,neg_mul,he,mul_assoc,hpt,add_neg_cancel]
  have hd₂ : star (a*T)*Z*(b*S) + star (b*S)*Z*(a*T) = 0 := by
    simpa only [star_mul,mul_assoc] using he'
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact htn (ContinuousLinearMap.ext h)
  have h := hd i j _ (P.mul_mem ha ht) _ (P.mul_mem hb hu) hd₁ hd₂ x
  have hnorm : ‖q (S x)‖^2 = ‖T x‖^2 := by
    rw [← qv_proj hqs hq',← qv_pull,he,← qv_one,← qv_pull,mul_one]
  have h₁ := hra (T x)
  have h₂ := hsb (S x)
  rw [← mul_apply_eq_comp,hpt] at h₁
  rw [hnorm] at h₂
  rw [mul_apply_eq_comp,mul_apply_eq_comp] at h
  have hh := mul_pos (by linarith only [hr,hs'] : 0 < r+s)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  linarith only [hh,h,h₁,h₂]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {Z : H →L[ℂ] H}
    {m : ℕ} {Y : Fin m → H →L[ℂ] H}

structure BothSigns (R : StarSubalgebra ℂ (H →L[ℂ] H)) (Z : H →L[ℂ] H) : Prop where
  mem : Z ∈ commutantAlgebra R
  self : star Z = Z
  iso : star Z*Z = 1
  pos : ∃ p ∈ commutantAlgebra R, star p = p ∧ p*p = p ∧ p ≠ 0 ∧ Z*p = p
  neg : ∃ p ∈ commutantAlgebra R, star p = p ∧ p*p = p ∧ p ≠ 0 ∧ (-Z)*p = p

theorem side_cover (hz : BothSigns R Z) (hd : PairBound R Z Y)
    (hm : ∀ i, Y i ∈ commutantAlgebra R) (hs : ∀ i, star (Y i) = Y i)
    {l : ℝ} {i : Fin m} {x : H} (hx : l*qv Z x < qv (Y i) x) :
    l ∈ Side R Z Y ∨ -l ∈ Side R (-Z) Y := by
  let P := commutantAlgebra R
  have hl : Y i-l • Z ∈ commutantAlgebra R :=
    P.sub_mem (hm i) (by rw [← Complex.coe_smul]; exact P.toSubalgebra.toSubmodule.smul_mem _ hz.mem)
  have hl' : star (Y i-l • Z) = Y i-l • Z := by rw [star_sub,hs,star_smul,star_trivial,hz.self]
  obtain ⟨r,hr,hr',_,hn,⟨δ,hδ,hb⟩,_⟩ := positive_slice hl hl' (x := x)
    (by rw [qv_sub,qv_smul]; exact sub_pos.mpr hx)
  by_cases h : ∃ y, 0 < qv (r*Z*r) y
  · obtain ⟨y,hy⟩ := h
    exact Or.inl (side_slice hz.mem hz.self hz.iso hr hr' hδ hb hy)
  by_cases h' : ∃ y, 0 < qv (r*(-Z)*r) y
  · obtain ⟨y,hy⟩ := h'
    exact Or.inr (side_slice (P.neg_mem hz.mem) (by rw [star_neg,hz.self])
      (by rw [star_neg,neg_mul_neg,hz.iso]) hr hr' hδ
      (by rw [neg_smul,smul_neg,neg_neg]; exact hb) hy)
  have he : r*Z*r = 0 := by
    apply qv_zero (by rw [star_mul,star_mul,hr',hz.self,mul_assoc])
    intro y
    have h₁ := not_lt.mp (not_exists.mp h y)
    have h₂ := not_lt.mp (not_exists.mp h' y)
    rw [mul_neg,neg_mul,qv_neg] at h₂
    exact le_antisymm h₁ (neg_nonpos.mp h₂)
  obtain ⟨y,hy⟩ : ∃ y, r y ≠ 0 := by
    by_contra! hh
    exact hn (ContinuousLinearMap.ext hh)
  have hb' := hb y
  have hy' : qv Z (r y) = 0 := by rw [← qv_pull,hr',he];simp [qv]
  rw [qv_sub,qv_smul,hy',mul_zero,sub_zero] at hb'
  have h₀ := hd i i r hr 0 P.zero_mem (by rw [hr',he,star_zero,zero_mul,zero_mul,zero_add])
    (by rw [mul_zero,star_zero,zero_mul,zero_mul,zero_add]) y
  have hzero : qv (Y i) ((0 : H →L[ℂ] H) y) = 0 := by simp [qv]
  rw [hzero,add_zero] at h₀
  exact ((mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))).not_ge (hb'.trans h₀)).elim

theorem pair_domination (hz : BothSigns R Z) (hf : FactorImage (commutantAlgebra R))
    (hd : PairBound R Z Y) (hm : ∀ i, Y i ∈ commutantAlgebra R) (hs : ∀ i, star (Y i) = Y i) :
    ∃ l : ℝ, ∀ i x, qv (Y i) x ≤ l*qv Z x := by
  by_contra! h
  obtain ⟨i,_,_⟩ := h 0
  obtain ⟨p,hp,hps,hpi,hpn,hpe⟩ := hz.pos
  obtain ⟨q,hq,hqs,hqi,hqn,hqe⟩ := hz.neg
  obtain ⟨a,ha⟩ := side_start (Y := Y) i hp hps hpi hpn hpe
  obtain ⟨b,hb⟩ := side_start (Y := Y) i hq hqs hqi hqn hqe
  let U := Side R Z Y
  let V := (fun l : ℝ => -l) ⁻¹' Side R (-Z) Y
  have hc : univ ⊆ U ∪ V := by
    intro l _
    obtain ⟨j,x,hx⟩ := h l
    exact side_cover hz hd hm hs hx
  have hv : -b ∈ V := by change - -b ∈ Side R (-Z) Y; rwa [neg_neg]
  obtain ⟨l,_,hl,hl'⟩ := isPreconnected_univ U V side_open (side_open.preimage continuous_neg)
    hc ⟨a,mem_univ _,ha⟩ ⟨-b,mem_univ _,hv⟩
  exact side_disjoint hf hz.self hz.mem hd hl hl'

end PureSW
end