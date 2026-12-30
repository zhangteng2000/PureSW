import SWStart.PacketKraus
import SWStart.PacketMean
import SWStart.PacketInterface
import SWStart.BandEstimate

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem StandardModular.rad_packet_band_error (d : StandardModular R x)
    (ha : a ∈ R) {s : ℝ} (hδ : 0 ≤ δ)
    (h : AzBand d.m (Metric.closedBall s δ) (a x)) :
    ‖radFreq d.j (Real.exp s) x a‖ ≤
      (Real.exp δ - Real.exp (-δ)) * ‖a x‖ := by
  have hh := azBandKMSError d ha hδ h
  rw [Complex.coe_smul] at hh
  have he : ‖radFreq d.j (Real.exp s) x a‖ =
      ‖Real.exp s • (d.j.J (star a x) - Real.exp (-s) • a x)‖ := by
    rw [radFreq,smul_sub,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul,
      norm_sub_rev]
  rw [he,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos s).le).trans_eq ?_
  rw [← mul_assoc,mul_sub,← Real.exp_add,← Real.exp_add,
    show s+(-s+δ) = δ by ring,show s+(-s-δ) = -δ by ring]

omit [DecidableEq ι] in
theorem StandardModular.rad_packet_band_sum (d : StandardModular R x)
    (hx : ‖x‖ = 1) (s : ι → ℝ) {f : ι → H →L[ℂ] H}
    (hf : ∀ i, f i ∈ R) (hδ : 0 ≤ δ)
    (h : ∀ i, AzBand d.m (Metric.closedBall (s i) δ) (f i x))
    (hc : ∀ y, ∑ i, ‖f i y‖^2 ≤ 2 * ‖y‖^2) :
    (∑ i, ‖radFreq d.j (Real.exp (s i)) x (f i)‖^2) ≤
      (Real.exp δ - Real.exp (-δ))^2 * 2 := by
  have hc' := hc x
  rw [hx,one_pow,mul_one] at hc'
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (d.rad_packet_band_error (hf i) hδ (h i)) 2).trans ?_
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hc' (sq_nonneg _)

theorem rad_packet_band_width (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (Real.exp δ - Real.exp (-δ))^2 * 2 ≤ ε := by
  let f (s : ℝ) := (Real.exp s - Real.exp (-s))^2 * 2
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨t,ht,h⟩ := Metric.continuousAt_iff.mp hf ε hε
  let δ := min 1 (t/2)
  have hd : 0 < δ := lt_min one_pos (half_pos ht)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  have hs : dist δ 0 < t := by
    rw [dist_zero_right,Real.norm_of_nonneg hd.le]
    exact (min_le_right _ _).trans_lt (half_lt_self ht)
  have he := h hs
  rw [show f 0 = 0 by simp [f],dist_zero_right] at he
  exact (le_abs_self (f δ)).trans he.le
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

omit [DecidableEq ι]

theorem rad_packet_band_row (f : ι → H →L[ℂ] H) (s : ι → ℝ)
    (h : ∀ y, ∑ i, ‖(Real.exp (s i):ℂ) • (star (f i) y)‖^2 ≤
      azRowConst^2 * (2 * ‖y‖^2)) :
    ‖∑ i, (Real.exp (s i))^2 • (f i*star (f i))‖ ≤ azRowConst^2 * 2 := by
  classical
  let g (i : ι) := (Real.exp (s i):ℂ) • star (f i)
  have hg (i : ι) : star (g i)*g i = (Real.exp (s i))^2 • (f i*star (f i)) := by
    simp only [g,star_smul,Complex.star_def,Complex.conj_ofReal,star_star,
      smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Complex.coe_smul,star_trivial,sq]
  simp only [← hg]
  apply radOperatorNorm _ (by positivity)
  intro y
  simpa only [g,smul_apply,mul_assoc] using h y

theorem rad_packet_permute {f : ι → H →L[ℂ] H}
    {τ : ι → ι} (hτ : Function.Involutive τ)
    (h : (∑ i, star (f i)*f i) = 1) :
    (∑ i, star (f (τ i))*f (τ i)) = 1 := by
  let e : ι ≃ ι := ⟨τ,τ,hτ,hτ⟩
  exact (e.sum_comp (fun i => star (f i)*f i)).trans h

def RadPacketSmall (R : StarSubalgebra ℂ (H →L[ℂ] H)) (j : ModConj H) (x : H)
    (e a : H →L[ℂ] H) : Prop :=
  ∀ C : ℝ, ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type) [Fintype J] (r : J → ℝ)
    (y : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ R) →
    ‖∑ i, star (y i)*y i‖ ≤ C → ‖∑ i, (r i)^2 • (y i*star (y i))‖ ≤ C →
    (∑ i, ‖radFreq j (r i) x (y i)‖^2) ≤ δ →
    (∑ i, ‖e ((y i*a-a*y i) x)‖^2) < ε
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

theorem StandardModular.rad_packet_defect (d : StandardModular R x)
    (hx : ‖x‖ = 1) (hp : AzPacketLower d)
    (ha : a ∈ R) (hs : star e = e) (he : e*a = a)
    (hflow : ∀ t, Commute (d.m.U t) e)
    (hsmall : RadPacketSmall R d.j x e a) :
    saDefect R x (a x) = 0 := by
  classical
  by_contra hd
  obtain ⟨γ,hγ,hl⟩ := d.rad_packet_lower ha hs he hflow hd
  let C := max 2 (azRowConst^2 * 2)
  obtain ⟨η,hη,ht⟩ := hsmall C (γ/4) (by positivity)
  obtain ⟨δ,hδ,hδ',hw⟩ := rad_packet_band_width hη
  obtain ⟨M,_,hM⟩ := hp a e (fun t => (hflow t).symm) hγ hδ hδ'
  obtain ⟨n,v,τ,hv,hu,hi,hj,hgap⟩ := hl M
  obtain ⟨J,hJ,s,f,hf,hband,hc,hr,hbig⟩ :=
    hM v (fun i => v (τ i)) hv (fun _ => hv _) (fun i => (hj i).symm)
      hu (rad_packet_permute hi hu) hgap
  have hc' : ‖∑ i, star (f i)*f i‖ ≤ C :=
    (radOperatorNorm f (by norm_num : (0 : ℝ) ≤ 2) hc).trans (le_max_left _ _)
  have hr' : ‖∑ i, (Real.exp (s i))^2 • (f i * star (f i))‖ ≤ C :=
    (rad_packet_band_row f s hr).trans (le_max_right _ _)
  exact hbig.not_gt (ht J (fun i => Real.exp (s i)) f (fun i => Real.exp_pos _) hf hc' hr'
    ((d.rad_packet_band_sum hx s hf hδ.le hband hc).trans hw))
end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x y : H} {j : ModConj H} {a b k e p : H →L[ℂ] H} {r : ℝ}
  {v : ℕ → H →L[ℂ] H}


variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {u w z : H →L[ℂ] H} {K C ε δ : ℝ}

/-- Identity links plus the spectral packet estimate exclude a
noncommutative supported element. -/
theorem StandardModular.rad_packet_commute
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (hp : AzPacketLower d)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (hflow : ∀ t, Commute (d.m.U t) e) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∀ (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
      (∀ T ∈ R, RadMixLimit R x T (E T)) →
      (∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
        (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i)) →
      (∀ T ∈ R, E T ∈ B) →
      (∀ f ∈ B, ∀ T ∈ R, E (f*T*star f) = f*E T*star f) →
      (∀ T ∈ R, ‖E T‖ ≤ ‖T‖) →
      (∀ t : ℝ, ∀ b ∈ B, FreqLink B d.j x e (Real.exp t) b b) →
      (∀ t : ℝ, ∃ K f, RadNormal B d.j x e (Real.exp t) K f) →
      ∀ a ∈ B, e*a = a → ∀ b ∈ B, Commute a b := by
  intro R B E hE hlin hmem hmul hbound hl hn a ha hsup b hb
  have hl' (r : ℝ) (hr : 0 < r) (u) (hu : u ∈ B) : FreqLink B d.j x e r u u := by
    simpa only [Real.exp_log hr] using hl (Real.log r) u hu
  have hn' (r : ℝ) (hr : 0 < r) : ∃ K f, RadNormal B d.j x e r K f := by
    simpa only [Real.exp_log hr] using hn (Real.log r)
  have hsmall : RadPacketSmall R d.j x e a := by
    intro C ε hε
    exact d.rad_packet_identity hx ha he C hε E hE hlin hmem hmul hbound hl' hn'
  exact d.stable_commute hx ha.1 (d.rad_packet_defect hx hp ha.1 he.self hsup hflow hsmall) hb
end PureSW
end
