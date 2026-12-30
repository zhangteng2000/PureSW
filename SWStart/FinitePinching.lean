import SWStart.PinchState

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

theorem pinch_norm (hs : star p = p) (hi : p*p = p) (a : H →L[ℂ] H) :
    ‖pinch p a‖ ≤ ‖a‖ := by
  let U := 1-p-p
  have hus : star U = U := by unfold U;rw [star_sub,star_sub,hs,star_one]
  have hui : U*U = 1 := by
    simp only [U,sub_mul,mul_sub,one_mul,mul_one,hi]
    abel
  have hu : U ∈ unitary (H →L[ℂ] H) := ⟨by rw [hus,hui],by rw [hus,hui]⟩
  have he : pinch p a + pinch p a = a + U*a*U := by
    simp only [pinch,U,sub_mul,mul_sub,one_mul,mul_one]
    abel
  have h := norm_add_le a (U*a*U)
  rw [CStarRing.norm_mul_mem_unitary _ hu,CStarRing.norm_mem_unitary_mul _ hu,← he,
    ← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

omit [CompleteSpace H] in
theorem pinch_commute (hi : p*p = p) (a : H →L[ℂ] H) : Commute p (pinch p a) := by
  have h : (1-p)*p = 0 := by rw [sub_mul,one_mul,hi,sub_self]
  have g : p*(1-p) = 0 := by rw [mul_sub,mul_one,hi,sub_self]
  change p * pinch p a = pinch p a * p
  unfold pinch
  rw [mul_add,add_mul,← mul_assoc,← mul_assoc p p,hi,
    ← mul_assoc p _ (1-p),← mul_assoc p (1-p),g,zero_mul,zero_mul,
    mul_assoc (p*a) p p,hi,mul_assoc ((1-p)*a),h,mul_zero]

theorem pinch_preserve (hr : p ∈ R) (hi : p*p = p)
    (hc : PreservesVectorState R x p) {a} (ha : a ∈ R) :
    ⟪x,pinch p a x⟫_ℂ = ⟪x,a x⟫_ℂ := by
  have h := hc _ (R.mul_mem ha hr)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp (a*p),mul_assoc a,hi] at h
  have g := hc a ha
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp a] at g
  have he : pinch p a = p*(a*p) + (a-p*a-(a*p-p*(a*p))) := by
    simp only [pinch,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  rw [he,add_apply,inner_add_right,h,sub_apply,inner_sub_right,sub_apply,
    inner_sub_right,sub_apply,inner_sub_right,g,h]
  abel

theorem finite_pinch {F : Set (H →L[ℂ] H)} (hF : F.Finite) (hj : JointCuts R x F) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      (∀ a ∈ R, E a ∈ R ∧ ‖E a‖ ≤ ‖a‖ ∧ ⟪x,E a x⟫_ℂ = ⟪x,a x⟫_ℂ ∧
        ∀ q ∈ F, Commute q (E a)) ∧
      ∀ d, (∀ q ∈ F, Commute d q) → ∀ a, E (d*a) = d*E a ∧ E (a*d) = E a*d := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨id, by simp⟩
  | @insert p F hp hF ih =>
    have sub := subset_insert p F
    have hj' : JointCuts R x F := fun q hq => by
      obtain ⟨a,b,c,e,f⟩ := hj q (sub hq)
      exact ⟨a,b,c,e,fun _ h => f _ (sub h)⟩
    obtain ⟨E,hE,hh⟩ := ih hj'
    obtain ⟨hr,hs,hi,hc,hc'⟩ := hj p (mem_insert _ _)
    refine ⟨fun a => pinch p (E a),?_,?_⟩
    · intro a ha
      obtain ⟨hm,hn,he,hf⟩ := hE a ha
      refine ⟨pinch_mem hr hm,(pinch_norm hs hi _).trans hn,
        (pinch_preserve hr hi hc hm).trans he,?_⟩
      rintro q (rfl|hq)
      · exact pinch_commute hi _
      · have h := (hc' q (sub hq)).symm
        exact (pinch_left h (E a)).symm.trans (by rw [(hf _ hq).eq,pinch_right h])
    · intro d hd a
      have h := hd p (mem_insert _ _)
      obtain ⟨hl,hr'⟩ := hh d (fun _ he => hd _ (sub he)) a
      dsimp only
      rw [hl,hr',pinch_left h,pinch_right h]
      exact ⟨rfl,rfl⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def CutSignal (x : H) (d a : H →L[ℂ] H) : ℝ :=
  ‖⟪x,(d*a) x⟫_ℂ - ⟪x,(a*d) x⟫_ℂ‖

def DetectCuts (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ L c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧
    ∀ S : Set (H →L[ℂ] H), ∀ x : H, ‖x‖ = 1 →
    ∀ d ∈ StarSubalgebra.centralizer ℂ S, star d = d → d*d = d →
    ∀ a ∈ StarSubalgebra.centralizer ℂ S, ‖a‖ ≤ L → c ≤ CutSignal x d a →
    ∀ b : ℝ, 0 < b → ∃ p ∈ StarSubalgebra.centralizer ℂ S,
      star p = p ∧ p*p = p ∧ CutError (StarSubalgebra.centralizer ℂ S) x p b ∧
        ε ≤ dist (d (p x)) (p (d x))


theorem approx_of_detect {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : DetectCuts H) : ApproximateCuts (commutantAlgebra C) := by
  let R := commutantAlgebra C
  intro x hx d hd hs hi hn
  unfold PreservesVectorState at hn
  push Not at hn
  obtain ⟨a,ha,hne⟩ := hn
  change ⟪x,(d*a) x⟫_ℂ ≠ ⟪x,(a*d) x⟫_ℂ at hne
  have hc : 0 < CutSignal x d a := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ε,hε,hh⟩ := h ‖a‖ _ hc
  refine ⟨ε,hε,?_⟩
  intro F hf hj hdF b hb
  let S := (C : Set (H →L[ℂ] H)) ∪ F
  let M := StarSubalgebra.centralizer ℂ S
  have hM (T) : T ∈ M ↔ T ∈ R ∧ ∀ q ∈ F, Commute T q := by
    rw [show M = StarSubalgebra.centralizer ℂ S from rfl,StarSubalgebra.mem_centralizer_iff]
    constructor
    · exact fun hT => ⟨commutant_iff.mpr fun _ he => (hT _ (Or.inl he)).1.symm,
        fun _ he => (hT _ (Or.inr he)).1.symm⟩
    · rintro ⟨hr,hf'⟩ T' (hT|hT)
      · exact ⟨(commutant_iff.mp hr _ hT).symm,
          (commutant_iff.mp hr _ (star_mem (show T' ∈ C from hT))).symm⟩
      · rw [(hj _ hT).2.1]
        exact ⟨(hf' _ hT).symm,(hf' _ hT).symm⟩
  obtain ⟨E,hE,he⟩ := finite_pinch hf hj
  have mem (u) (hu : u ∈ R) : E u ∈ M := (hM _).mpr
    ⟨(hE _ hu).1,fun _ ht => ((hE u hu).2.2.2 _ ht).symm⟩
  have sig : CutSignal x d a = CutSignal x d (E a) := by
    unfold CutSignal
    rw [← (hE _ (R.mul_mem hd ha)).2.2.1,← (hE _ (R.mul_mem ha hd)).2.2.1,
      (he d hdF a).1,(he d hdF a).2]
  obtain ⟨p,hp,hs',hi',hb',hl⟩ := hh S x hx d ((hM _).mpr ⟨hd,hdF⟩) hs hi
    (E a) (mem a ha) (hE _ ha).2.1 sig.le b hb
  obtain ⟨hr,hm⟩ := (hM p).mp hp
  refine ⟨p,hr,hs',hi',hm,?_,hl⟩
  intro u hu hn'
  have hcut (q) (hq : q ∈ R) (hc' : ∀ w ∈ F, Commute q w) :
      ⟪x,(q*u*q) x⟫_ℂ = ⟪x,(q*E u*q) x⟫_ℂ := by
    rw [← (hE _ (R.mul_mem (R.mul_mem hq hu) hq)).2.2.1,
      (he q hc' (q*u)).2,(he q hc' u).1]
  have hg : ∀ w ∈ F, Commute (1-p) w :=
    fun _ hw => (Commute.one_left _).sub_left (hm _ hw)
  have hφ : ⟪x,pinch p u x⟫_ℂ = ⟪x,pinch p (E u) x⟫_ℂ := by
    rw [pinch,pinch,add_apply,add_apply,inner_add_right,inner_add_right,
      hcut p hr hm,hcut (1-p) (R.sub_mem R.one_mem hr) hg]
  rw [← (hE _ hu).2.2.1,hφ]
  exact hb' _ (mem u hu) ((hE _ hu).2.1.trans hn')

end PureSW
end