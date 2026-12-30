import SWStart.MvNNormal

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_unit_segment (hp : MvNProj C p) (hi : ¬ MvNFinite C p) :
    ∃ q v, MvNLink C p q v ∧ p*q=q ∧ q≠p := by
  unfold MvNFinite at hi
  push Not at hi
  obtain ⟨s,hs,hsp,⟨q,v,hv,hq⟩,hne⟩ := hi
  refine ⟨q,v,hv,mvn_mul_chain hsp hq,?_⟩
  intro he
  apply hne
  rw [he] at hq
  exact hsp.symm.trans (hp.rev hs hq)

theorem mvn_succ_segment {u : H →L[ℂ] H}
    (h : MvNLink C p q v) (hpq : p*q=q) (k : MvNLink C p r u) :
    ∃ s, MvNLink C p s (u*v) ∧ r*s=s ∧ MvNLe C (p-q) (r-s) := by
  have h₁ := k.restrict h.dst hpq
  have h₂ := h.comp h₁
  rw [mul_assoc u q v,h.cut'] at h₂
  have h₃ := k.restrict (h.src.sub h.dst hpq) (h.src.fix_sub h.dst hpq).1
  rw [mul_sub,k.cut,sub_mul,k.term] at h₃
  exact ⟨_,h₂,by rw [← mul_assoc,← mul_assoc,k.cut'],h₃.le⟩

theorem mvn_infinite_steps (hp : MvNProj C p) (hi : ¬ MvNFinite C p) :
    ∃ b, MvNProj C b ∧ b≠0 ∧
      ∃ P : ℕ → H →L[ℂ] H, P 0=p ∧ (∀ n, MvNProj C (P n)) ∧
        (∀ n, P n*P (n+1)=P (n+1)) ∧ ∀ n, MvNLe C b (P n-P (n+1)) := by
  obtain ⟨q,v,hv,hq,hne⟩ := mvn_unit_segment hp hi
  let A := {r | ∃ u, MvNLink C p r u}
  have step (r : A) : ∃ s : A, r.val*s.val=s.val ∧ MvNLe C (p-q) (r.val-s.val) := by
    obtain ⟨u,h⟩ := r.property
    obtain ⟨s,k,hs,he⟩ := mvn_succ_segment hv hq h
    exact ⟨⟨s,_,k⟩,hs,he⟩
  choose F hF using step
  let G : ℕ → A := Nat.rec (motive := fun _ => A) ⟨p,p,hp.link⟩ (fun _ => F)
  refine ⟨_,hp.sub hv.dst hq,sub_ne_zero.mpr hne.symm,fun n => (G n).val,rfl,
    fun i => ?_,fun i => (hF (G i)).1,fun i => (hF (G i)).2⟩
  obtain ⟨u,h⟩ := (G i).property
  exact h.dst

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_cover [SeparableSpace H] (hf : FactorImage (commutantAlgebra C))
    (hq : MvNProj C q) (hne : q≠0) :
    ∃ P : ℕ → H →L[ℂ] H, P 0=1 ∧ (∀ i, MvNLe C (P i-P (i+1)) q) ∧
      ∀ x, Tendsto (fun i => P i x) atTop (𝓝 0) := by
  let Y (i : ℕ) := denseSeq H (Nat.unpair i).1
  let A := {e | MvNProj C e}
  have next (i : ℕ) (e : A) : ∃ d : A, e.val*d.val=d.val ∧ MvNLe C (e.val-d.val) q ∧
      ∀ f, MvNLe C f q → e.val*f=f → ‖f (Y i)‖ ≤ 2*‖(e.val-d.val) (Y i)‖ := by
    obtain ⟨u,hu,he,h⟩ := mvn_take e.property q (Y i)
    obtain ⟨hw,hw'⟩ := e.property.fix_sub hu.src he
    refine ⟨⟨_,e.property.sub hu.src he⟩,hw,?_⟩
    change MvNLe C (e.val-(e.val-u)) q ∧ _
    simp only [hw']
    exact ⟨hu,h⟩
  choose F hF using next
  let G (i : ℕ) : A := Nat.rec (motive := fun _ => A) ⟨1,mvn_one⟩ F i
  let P (i : ℕ) := (G i).val
  have hP (i) : MvNProj C (P i) := (G i).property
  have hd (i) : P i*P (i+1)=P (i+1) := (hF i (G i)).1
  obtain ⟨r,hr,hl,hs,_⟩ := mvn_strong_inf hP hd
  refine ⟨P,rfl,fun i => (hF i (G i)).2.1,?_⟩
  suffices hz : r=0 by
    intro x
    simpa only [hz,zero_apply] using hl x
  by_contra hn
  obtain ⟨e,d,v,hv,he,hh,he'⟩ := mvn_piece hf hr hq hn hne
  have hm : MvNLe C e q := ⟨d,v,hv,hh⟩
  apply he'
  apply mvn_zero_on_dense
  intro k
  let I (j : ℕ) := Nat.pair k j
  have hi : Tendsto I atTop atTop := tendsto_atTop_mono
    (fun j => Nat.right_le_pair k j) tendsto_id
  let y := denseSeq H k
  have hb (i : ℕ) : ‖e y‖ ≤ 2*‖P (I i) y-P (I i+1) y‖ := by
    have hh' := (hF (I i) (G (I i))).2.2 e hm (mvn_mul_chain (hs (I i)) he)
    rw [show Y (I i)=y by simp [Y,I,y]] at hh'
    exact hh'
  have ht := ((((hl y).sub ((hl y).comp (tendsto_add_atTop_nat 1))).norm.const_mul (2 : ℝ))).comp hi
  have h0 : ‖e y‖ ≤ 0 := by
    simpa only [sub_self,norm_zero,mul_zero] using
      le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hb)
  exact h0.trans zero_le_one

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_ortho_gaps {P : ℕ → H →L[ℂ] H} (hP : ∀ i, MvNProj C (P i))
    (hd : ∀ i, P i*P (i+1)=P (i+1)) :
    (∀ i, MvNProj C (P i-P (i+1))) ∧
    (∀ i, P 0*(P i-P (i+1))=P i-P (i+1)) ∧
    (∀ i j : ℕ, i≠j → (P i-P (i+1))*(P j-P (j+1))=0) := by
  let A (j : ℕ) := P j-P (j+1)
  have ha (j) : MvNProj C (A j) := (hP _).sub (hP _) (hd _)
  have ht (j) : P 0*A j=A j := by
    unfold A
    rw [mul_sub,mvn_descend hP hd (Nat.zero_le j),
      mvn_descend hP hd (Nat.zero_le (j+1))]
  have hx (i j : ℕ) (hij : i<j) : A i*A j=0 := by
    unfold A
    rw [sub_mul,mul_sub,mul_sub,
      mvn_descend hP hd (show i≤j by omega),
      mvn_descend hP hd (show i≤j+1 by omega),
      mvn_descend hP hd (show i+1≤j by omega),
      mvn_descend hP hd (show i+1≤j+1 by omega),sub_self]
  refine ⟨ha,ht,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hx i j h
  · exact (ha i).orth (ha j) (hx j i h)

theorem mvn_infinite_full [SeparableSpace H] (hf : FactorImage (commutantAlgebra C))
    (hp : MvNProj C p) (hi : ¬ MvNFinite C p) : MvNLe C 1 p := by
  obtain ⟨b,hb,hn,P,h₀,hP,hd,hl⟩ := mvn_infinite_steps hp hi
  obtain ⟨Q,hq,hQ,hz⟩ := mvn_cover hf hb hn
  obtain ⟨h₁,h₂,h₃⟩ := mvn_ortho_gaps hP hd
  obtain ⟨e,he,he'⟩ := mvn_series_embed
    (P := fun j => Q j-Q (j+1)) (Q := fun j => P j-P (j+1))
    (fun j => (hQ j).trans (hl j)) h₁ h₂ h₃
  have ht (n : ℕ) : (1-e)*Q n=1-e := by
    induction n with
    | zero => rw [hq,mul_one]
    | succ n ih =>
      have hh : (1-e)*(Q n-Q (n+1))=0 := by rw [sub_mul,one_mul,he' n,sub_self]
      rw [mul_sub,ih] at hh
      exact (sub_eq_zero.mp hh).symm
  have h : 1-e=0 := by
    apply ContinuousLinearMap.ext
    intro x
    have ht' := ((1-e).continuous.tendsto _).comp (hz x)
    have hc : (fun n => (1-e) (Q n x)) = fun _ : ℕ => (1-e) x := by
      funext n
      exact DFunLike.congr_fun (ht n) x
    change Tendsto (fun n => (1-e) (Q n x)) atTop (𝓝 ((1-e) 0)) at ht'
    rw [hc,map_zero] at ht'
    exact tendsto_nhds_unique tendsto_const_nhds ht'
  rwa [← sub_eq_zero.mp h,h₀] at he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_infinite_copies [SeparableSpace H] (hf : FactorImage (commutantAlgebra C))
    (hi : ∀ q, MvNProj C q → q≠0 → ¬ MvNFinite C q)
    (hp : MvNProj C p) (hne : p≠0) :
    ∃ U : ℕ → H →L[ℂ] H, (∀ i, U i ∈ commutantAlgebra C) ∧
      (∀ i, star (U i)*U i=1) ∧ (∀ i, p*U i=U i) ∧
      ∀ i j, i≠j → star (U i)*U j=0 := by
  obtain ⟨b,hb,hn,P,h₀,hP,hd,hl⟩ := mvn_infinite_steps hp (hi p hp hne)
  obtain ⟨h₁,h₂,h₃⟩ := mvn_ortho_gaps hP hd
  have hf₁ := mvn_infinite_full hf hb (hi b hb hn)
  let A (i : ℕ) := P i-P (i+1)
  have hu (i) : ∃ v ∈ commutantAlgebra C, star v*v=1 ∧ A i*v=v :=
    (hf₁.trans (hl i)).op
  choose U hU hunit hs using hu
  refine ⟨U,hU,hunit,?_,?_⟩
  · intro i
    rw [← h₀]
    exact mvn_mul_chain (h₂ i) (hs i)
  · intro i j hij
    have he : star (U i)*A i=star (U i) := by
      rw [← show star (A i)=A i from (h₁ i).sa,← star_mul]
      exact congrArg star (hs i)
    calc star (U i)*U j = star (U i)*A i*(A j*U j) := by rw [he,hs]
         _ = 0 := by rw [mul_assoc,← mul_assoc (A i),show A i*A j=0 from h₃ i j hij,zero_mul,mul_zero]

end PureSW
end
