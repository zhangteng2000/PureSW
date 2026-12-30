import SWStart.Obstruction

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ}

/-- For any finite family of vectors, a single sequence of half-sums (1 + bₙ)/2 approximates the bicommutant projection on all of them. -/
theorem approach_projection (π : Rep A H) {p : H →L[ℂ] H}
    (hp : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map π) p)
    (hs : star p = p) (hi : p*p = p) (y : Fin m → H) :
    ∃ b : ℕ → A, (∀ n, ‖b n‖ ≤ 1) ∧
      ∀ i, Tendsto (fun n => π ((1/2:ℂ) • (1+b n)) (y i)) atTop (𝓝 (p (y i))) := by
  let x := ∑ i : Fin m, slot i.val (y i)
  have hxi (i : Fin m) : x i = y i := by
    unfold x
    rw [lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single i]
    · rw [slot_eq,lp.coeFn_single,Pi.single_eq_same]
    · intro j _ hne
      rw [slot_eq,lp.coeFn_single,Pi.single_eq_of_ne (show i.val ≠ j.val from
        fun h => hne (Fin.ext h.symm))]
    · simp
  let U := p+p-1
  have hU : star U = U := by simp only [U,star_sub,star_add,star_one,hs]
  have hI : U*U = 1 := by
    simp only [U,sub_mul,add_mul,mul_sub,mul_add,mul_one,one_mul,hi]
    abel
  have hD : DoubleCommutes ((⊤ : StarSubalgebra ℂ A).map (copiesRep π)) (diagonalEmbed H U) := by
    intro T ht
    apply amplify_commutation T U ((⊤ : StarSubalgebra ℂ A).map π : Set (H →L[ℂ] H))
    · rintro _ ⟨a,_,rfl⟩
      exact ht _ ⟨a,by trivial,rfl⟩
    · intro t h
      exact ((hp t h).add_right (hp t h)).sub_right (Commute.one_right _)
  have hY : star (diagonalEmbed H U) ((diagonalEmbed H U) x) = x := by
    rw [← mul_apply_eq_comp,← map_star,hU,← map_mul,hI,map_one,one_apply_eq_self]
  obtain ⟨b,hb,hl⟩ := approach_unit (copiesRep π) hD rfl hY
  refine ⟨b,hb,fun i => ?_⟩
  have hh := (((slot i.val).toContinuousLinearMap.adjoint.continuous).tendsto _).comp hl
  have ht : Tendsto (fun n => π (b n) (y i)) atTop (𝓝 (U (y i))) := by
    change Tendsto (fun n => (slot i.val).toContinuousLinearMap.adjoint (repeatOp (π (b n)) x))
      atTop (𝓝 ((slot i.val).toContinuousLinearMap.adjoint (repeatOp U x))) at hh
    simpa only [slot_adjoint,repeat_apply,hxi] using hh
  have hh' := ((tendsto_const_nhds (x := y i)).add ht).const_smul (1/2:ℂ)
  have hv : (1/2:ℂ) • (y i+U (y i)) = p (y i) := by
    unfold U
    rw [sub_apply,add_apply,one_apply_eq_self,add_sub_cancel,← two_smul ℂ,smul_smul,
      show (1/2:ℂ)*2 = 1 by norm_num,one_smul]
  rw [hv] at hh'
  simpa only [map_smul,map_add,map_one,smul_apply,add_apply,one_apply_eq_self] using hh'

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem combine_contractions {a b c : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    let p := (1/2:ℂ) • (1+c)
    ‖star p*a*p+star (1-p)*b*(1-p)‖ ≤ 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  have cut (z : A) (hz : ‖z‖ ≤ 1) : star z*z ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hz
  have halve {x y : A} (h : x+x ≤ y+y) : x ≤ y := by
    rw [← two_smul ℝ,← two_smul ℝ] at h
    have hh := smul_le_smul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [smul_smul,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,one_smul] at hh
  let p := (1/2:ℂ) • (1+c)
  have hp : p+p = 1+c := by
    unfold p
    rw [← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]
  have he : star p*p+star (1-p)*(1-p) ≤ 1 := by
    apply halve
    have he' : (star p*p+star (1-p)*(1-p))+(star p*p+star (1-p)*(1-p)) = 1+star c*c := by
      have hcc : c = p+p-1 := by rw [hp,add_sub_cancel_left]
      rw [hcc]
      simp only [star_sub,star_add,star_one,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
      abel
    exact he'.trans_le (add_le_add (le_refl (1:A)) (cut c hc))
  have row (u v : A) :
      star (star p*u+star (1-p)*v)*(star p*u+star (1-p)*v) ≤ star u*u+star v*v := by
    let d := star p*u+star (1-p)*v
    let t := star c*(u-v)
    have ht : star t*t ≤ star (u-v)*(u-v) := by
      have hu := star_left_conjugate_le_conjugate (cut (star c) (by rwa [norm_star])) (u-v)
      simpa only [t,star_mul,mul_assoc,one_mul] using hu
    have hd : d+d = u+v+t := by
      have hcc : c = p+p-1 := by rw [hp,add_sub_cancel_left]
      unfold d t
      rw [hcc]
      simp only [star_sub,star_add,star_one,sub_mul,mul_sub,add_mul,one_mul]
      abel
    apply halve
    apply halve
    change (star d*d+star d*d)+(star d*d+star d*d) ≤ _
    rw [show (star d*d+star d*d)+(star d*d+star d*d) = star (d+d)*(d+d) by
      rw [star_add d d,add_mul (star d) (star d) (d+d),mul_add (star d) d d],hd]
    have eq : star (u+v+t)*(u+v+t)+star (u+v-t)*(u+v-t) =
        star (u+v)*(u+v)+star (u+v)*(u+v)+(star t*t+star t*t) := by
      simp only [star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub];abel
    calc
      _ ≤ _ := le_add_of_nonneg_right (star_mul_self_nonneg (u+v-t))
      _ = _ := eq
      _ ≤ _ := add_le_add (le_refl _) (add_le_add ht ht)
      _ = _ := by simp only [star_sub,star_add,sub_mul,mul_sub,mul_add,add_mul];abel
  have ha' := star_left_conjugate_le_conjugate (cut a ha) p
  have hb' := star_left_conjugate_le_conjugate (cut b hb) (1-p)
  rw [mul_one] at ha' hb'
  have hh := (row (a*p) (b*(1-p))).trans (by
    simpa only [star_mul,mul_assoc] using (add_le_add ha' hb').trans he)
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hh
  rw [CStarRing.norm_star_mul_self] at hn
  simp only [mul_assoc]
  nlinarith

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projected_limit (π : Rep A H) (a b : A) (x y : H) {c : ℕ → A}
    (hl : Tendsto (fun n => π (c n) x) atTop (𝓝 y)) :
    Tendsto (fun n => vectorFunctional π x
      (star (c n)*a*c n+star (1-c n)*b*(1-c n))) atTop
      (𝓝 (vectorFunctional π y a + vectorFunctional π (x-y) b)) := by
  have hl' : Tendsto (fun n => π (1-c n) x) atTop (𝓝 (x-y)) := by
    simpa only [map_sub,map_one,sub_apply,one_apply_eq_self] using
      (tendsto_const_nhds (x := x)).sub hl
  have e (d t : A) : vectorFunctional π x (star d*t*d) = ⟪π d x,π t (π d x)⟫_ℂ := by
    change sandwich d (vectorFunctional π x) t = _
    rw [sandwich_vector,vector_at]
  simp only [map_add,e]
  exact (hl.inner (((π a).continuous.tendsto _).comp hl)).add
    (hl'.inner (((π b).continuous.tendsto _).comp hl'))

variable {m : ℕ} (B : StarSubalgebra ℂ A) (τ : Rep A H)

def SeparatedSupports (x : Fin m → H) : Prop :=
  ∀ i, ∃ p : H →L[ℂ] H, DoubleCommutes (B.map τ) p ∧ star p = p ∧ p*p = p ∧
    p (x i) = x i ∧ ∀ j, j ≠ i → p (x j) = 0

theorem separate_tests [IsClosed (B : Set A)] {x : Fin m → H}
    (hs : SeparatedSupports B τ x) {π ρ : Fin m → Rep A H}
    (hp : ∀ i, ExtendsOn B τ (π i)) (hr : ∀ i, ExtendsOn B τ (ρ i))
    (a : Fin m → A) (ha : ∀ i, ‖a i‖ ≤ 1) (S : Finset (Fin m)) (δ : ℝ)
    (hu : ∀ b : A, ‖b‖ ≤ 1 →
      ∑ i ∈ S, ((vectorFunctional (π i) (x i) b - vectorFunctional (ρ i) (x i) b).re) ≤ δ) :
    ∑ i ∈ S, ((vectorFunctional (π i) (x i) (a i) -
      vectorFunctional (ρ i) (x i) (a i)).re) ≤ δ := by
  induction S using Finset.induction_on generalizing δ with
  | empty => simpa only [Finset.sum_empty] using hu 0 (by simp)
  | @insert i S hi ih =>
    obtain ⟨p,hd,hs',hi',hx,hz⟩ := hs i
    have hd' : DoubleCommutes ((⊤ : StarSubalgebra ℂ B).map (τ.comp B.subtype)) p := by
      intro t ht
      apply hd
      rintro _ ⟨b,hb,rfl⟩
      exact ht _ ⟨⟨b,hb⟩,by trivial,rfl⟩
    obtain ⟨u,hu',hl⟩ := approach_projection (τ.comp B.subtype) hd' hs' hi' x
    let c (n : ℕ) : A := (1/2:ℂ) • (1+(u n : A))
    rw [Finset.sum_insert hi,add_comm,← le_sub_iff_add_le]
    apply ih
    intro b hb
    let d (n : ℕ) := star (c n)*a i*c n+star (1-c n)*b*(1-c n)
    let f (j : Fin m) (a : A) :=
      (vectorFunctional (π j) (x j) a-vectorFunctional (ρ j) (x j) a).re
    have hh (j : Fin m) (σ : Rep A H) (he : ExtendsOn B τ σ) :
        Tendsto (fun n => σ (c n) (x j)) atTop (𝓝 (p (x j))) := by
      have hc (n : ℕ) : c n ∈ B := B.smul_mem (B.add_mem B.one_mem (u n).property) _
      simp only [he _ (hc _)]
      exact hl j
    have hh' (j : Fin m) :
        Tendsto (fun n => f j (d n)) atTop (𝓝
        ((vectorFunctional (π j) (p (x j)) (a i) + vectorFunctional (π j) (x j-p (x j)) b) -
          (vectorFunctional (ρ j) (p (x j)) (a i) + vectorFunctional (ρ j) (x j-p (x j)) b)).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((projected_limit _ (a i) b _ _ (hh j _ (hp j))).sub
        (projected_limit _ (a i) b _ _ (hh j _ (hr j))))
    have hit : Tendsto (fun n => f i (d n)) atTop (𝓝 (f i (a i))) := by
      simpa only [f,hx,sub_self,vector_at,map_zero,inner_zero_left,add_zero] using hh' i
    have hothers (j : Fin m) (hj : j ∈ S) :
        Tendsto (fun n => f j (d n)) atTop (𝓝 (f j b)) := by
      simpa only [f,hz j (fun e => hi (e ▸ hj)),sub_zero,vector_at,map_zero,inner_zero_left,
        zero_add] using hh' j
    rw [le_sub_iff_add_le,add_comm]
    apply le_of_tendsto (hit.add (tendsto_finsetSum S hothers))
    filter_upwards with n
    change f i (d n) + ∑ j ∈ S, f j (d n) ≤ δ
    rw [← Finset.sum_insert hi (f := fun j => f j (d n))]
    exact hu (d n) (combine_contractions (ha i) hb (show ‖(u n : A)‖ ≤ 1 from hu' n))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem real_test (f : A →L[ℂ] ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 1 ∧ ‖f‖ ≤ (f a).re + ε := by
  by_contra! hu
  have hh := hu 0 (by simp)
  rw [map_zero,Complex.zero_re,zero_add] at hh
  have hd : ‖f‖ ≤ ‖f‖-ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith)
    intro x hx
    by_cases h : f x = 0
    · rw [h,norm_zero];linarith
    let t := (‖f x‖ : ℂ) / f x
    have ht : ‖t • x‖ ≤ 1 := by
      rw [norm_smul,hx,mul_one]
      unfold t
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]
    have hu' := hu _ ht
    rw [map_smul,smul_eq_mul,show t*f x = (‖f x‖ : ℂ) from div_mul_cancel₀ _ h,
      Complex.ofReal_re] at hu'
    linarith
  linarith

variable {m : ℕ} (B : StarSubalgebra ℂ A) (τ : Rep A H)

/-- Norm additivity for orthogonal supports as needed in Section 3 of the manuscript. -/
theorem orthogonal_norm [IsClosed (B : Set A)] {x : Fin m → H}
    (hs : SeparatedSupports B τ x) {π ρ : Fin m → Rep A H}
    (hp : ∀ i, ExtendsOn B τ (π i)) (hr : ∀ i, ExtendsOn B τ (ρ i)) :
    ‖∑ i, (vectorFunctional (π i) (x i)-vectorFunctional (ρ i) (x i))‖ =
      ∑ i, ‖vectorFunctional (π i) (x i)-vectorFunctional (ρ i) (x i)‖ := by
  let f (i : Fin m) := vectorFunctional (π i) (x i)-vectorFunctional (ρ i) (x i)
  apply le_antisymm (norm_sum_le _ f)
  apply le_of_forall_pos_lt_add
  intro ε he
  let r := ε / ((m:ℝ)+1)
  have hr' : 0 < r := by unfold r;positivity
  choose a ha hh using fun i => real_test (f i) hr'
  have hl : ∑ i, (f i (a i)).re ≤ ‖∑ i, f i‖ := by
    apply separate_tests B τ hs hp hr a ha
    intro b hb
    change ∑ i, (f i b).re ≤ _
    rw [← Complex.re_sum,← sum_apply]
    exact (Complex.re_le_norm _).trans (((∑ i, f i).le_opNorm b).trans
      (mul_le_of_le_one_right (norm_nonneg _) hb))
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hk : ((m:ℝ)+1)*r = ε := mul_div_cancel₀ _ (by positivity)
  change ∑ i, ‖f i‖ < ‖∑ i, f i‖ + ε
  linarith

theorem partition_distance [IsClosed (B : Set A)] {v : Fin m → H →L[ℂ] H}
    (hv : IsoPartition v) (x : H) (hs : SeparatedSupports B τ (fun i => star (v i) x))
    {π ρ : Fin m → Rep A H}
    (hp : ∀ i, ExtendsOn B τ (π i)) (hr : ∀ i, ExtendsOn B τ (ρ i)) :
    dist (vectorFunctional (sumRep hv π) x) (vectorFunctional (sumRep hv ρ) x) =
      ∑ i, dist (vectorFunctional (π i) (star (v i) x)) (vectorFunctional (ρ i) (star (v i) x)) := by
  have eq (r : Fin m → Rep A H) : vectorFunctional (sumRep hv r) x =
      ∑ i, vectorFunctional (r i) (star (v i) x) := by
    ext a : 1
    rw [sum_apply,sum_forms]
  simp only [dist_eq_norm,eq]
  rw [← Finset.sum_sub_distrib]
  exact orthogonal_norm B τ hs hp hr

end PureSW
end