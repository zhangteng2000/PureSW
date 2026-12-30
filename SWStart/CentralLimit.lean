import SWStart.LocalCuts

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}


theorem local_stable [SeparableSpace H] (h : LocalCutProperty R)
    {x : H} (hx : ‖x‖ = 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∃ G : Set (H →L[ℂ] H), JointCuts R z G ∧
      ∀ d ∈ R, star d = d → d*d = d →
        (∀ p ∈ G, Commute d p) → PreservesVectorState R z d := by
  obtain ⟨f,hm,hs,ha⟩ := cut_sequence (R := R)
    ⟨x,hx,∅,finite_empty,by simp [JointCuts],1,one_pos⟩
  obtain ⟨z,ht,hz,hl⟩ := stage_converges hm hs
  have hc := cuts_at_limit hm ht
  exact ⟨z,hz,⋃ i, (f i).family,hc,fun _ hd ht' hi he =>
    stable_projection h hz hc hl ha hd ht' hi he⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule

theorem vanish_of_projections (S : Set (H →L[ℂ] H)) (hs : ∀ a ∈ S, star a ∈ S)
    (g : (H →L[ℂ] H) →L[ℂ] ℂ) (h1 : g 1 = 0)
    (hz : ∀ p : H →L[ℂ] H, star p = p → p*p = p →
      (∀ a ∈ S, Commute p a) → g p = 0)
    (T : H →L[ℂ] H) (ht : ∀ a ∈ S, Commute T a) : g T = 0 := by
  have estimate (n : ℕ) (x : H →L[ℂ] H) (hx : IsSelfAdjoint x)
      (hc : ∀ a ∈ S, Commute x a) :
      ‖g x‖ ≤ ‖g‖*‖x‖ * (1/(2:ℝ))^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,mul_one]
      exact g.le_opNorm x
    | succ n ih =>
      obtain ⟨p,hp,hi,hpc,hn⟩ := halve_selfadjoint hx
      have hpm (a : H →L[ℂ] H) (ha : a ∈ S) := hpc a (hc a ha) (hc _ (hs a ha))
      have hzp := hz p hp hi hpm
      let r := ‖x‖ / 2
      let y := r • (p+p-1)
      have hy : IsSelfAdjoint y := by
        show star (r • (p+p-1)) = r • (p+p-1)
        rw [star_smul,star_sub,star_add,hp,star_one,star_trivial]
      have comm (v : H →L[ℂ] H) (hv : Commute p v) : Commute y v := by
        have he := ((hv.add_left hv).sub_left (Commute.one_left v)).eq
        change (r • (p+p-1))*v = v*(r • (p+p-1))
        rw [smul_mul_assoc,mul_smul_comm,he]
      have h := ih (x-y) (hx.sub hy)
        (fun a ha => (hc a ha).sub_left (comm _ (hpm _ ha)))
      have he : g y = 0 := by
        unfold y
        rw [← Complex.coe_smul, map_smul, map_sub, map_add, hzp, h1]
        simp
      rw [map_sub,he,sub_zero] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
        (by positivity : 0 ≤ ‖g‖)) (by positivity : 0 ≤ (1/(2:ℝ))^n)).trans (by
          rw [pow_succ]; apply le_of_eq; ring))
  let C := StarSubalgebra.centralizer ℂ S
  have hTC : T ∈ C := (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    (fun a ha => ⟨(ht _ ha).eq.symm,(ht _ (hs _ ha)).eq.symm⟩)
  have hpart (u : selfAdjoint C) : g (u.val : H →L[ℂ] H) = 0 := by
    let x : H →L[ℂ] H := u.val.val
    have hx : IsSelfAdjoint x := congrArg (fun a : C => a.val) u.property.star_eq
    have hc (a) (ha : a ∈ S) : Commute x a :=
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp u.val.property _ ha).1.symm
    have hz0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (‖g‖*‖x‖)
    rw [mul_zero] at hz0
    have hle := ge_of_tendsto hz0 (Eventually.of_forall fun n => estimate n x hx hc)
    exact norm_le_zero_iff.mp hle
  let t : C := ⟨T,hTC⟩
  have he := congrArg (fun a : C => a.val) (realPart_add_I_smul_imaginaryPart t)
  change (ℜ t).val.val + Complex.I • (ℑ t).val.val = T at he
  rw [← he]
  rw [map_add,map_smul,hpart,hpart,smul_zero,add_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}


theorem maximal_cuts {z : H} {G : Set (H →L[ℂ] H)} (hg : JointCuts R z G)
    (ht : ∀ d ∈ R, star d = d → d*d = d →
      (∀ p ∈ G, Commute d p) → PreservesVectorState R z d) :
    ∃ F : Set (H →L[ℂ] H), JointCuts R z F ∧
      ∀ d ∈ R, star d = d → d*d = d → (∀ q ∈ F, Commute d q) → d ∈ F := by
  let M := {F | JointCuts R z F}
  have hup (c : Set (Set (H →L[ℂ] H))) (h : c ⊆ M) (hc : IsChain (· ⊆ ·) c) :
      ∃ F ∈ M, ∀ D ∈ c, D ⊆ F := by
    refine ⟨⋃₀ c,?_,fun D hD => subset_sUnion_of_mem hD⟩
    intro p hp
    obtain ⟨D,hD,hd⟩ := mem_sUnion.mp hp
    obtain ⟨a,b,d,e,_⟩ := h hD p hd
    refine ⟨a,b,d,e,?_⟩
    intro q hq
    obtain ⟨E,hE,he⟩ := mem_sUnion.mp hq
    obtain ⟨L,hL,h1,h2⟩ := hc.directedOn D hD E hE
    exact (h hL p (h1 hd)).2.2.2.2 q (h2 he)
  obtain ⟨F,hsub,hF,hmax⟩ := zorn_subset_nonempty M (fun c h hc _ => hup c h hc) G hg
  refine ⟨F,hF,?_⟩
  intro p hr hs hi hc
  have h : insert p F ∈ M := by
    rintro t (rfl|ht')
    · refine ⟨hr,hs,hi,ht _ hr hs hi (fun _ h => hc _ (hsub h)),?_⟩
      rintro q (rfl|hq)
      · exact Commute.refl _
      · exact hc q hq
    · obtain ⟨a,b,d,e,f⟩ := hF t ht'
      refine ⟨a,b,d,e,?_⟩
      rintro q (rfl|hq)
      · exact (hc _ ht').symm
      · exact f q hq
  exact hmax h (subset_insert _ _) (mem_insert _ _)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem masa_of_maximal_cuts {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    {z : H} (hz : ‖z‖ = 1) {F : Set (H →L[ℂ] H)}
    (hf : JointCuts (commutantAlgebra C) z F)
    (hm : ∀ d ∈ commutantAlgebra C, star d = d → d*d = d →
      (∀ q ∈ F, Commute d q) → d ∈ F) :
    HasCentralizedMASA (commutantAlgebra C) := by
  let S := (C : Set (H →L[ℂ] H)) ∪ F
  have hs : ∀ T ∈ S, star T ∈ S := by
    rintro T (h|h)
    · exact Or.inl (star_mem h)
    · rw [(hf T h).2.1]
      exact Or.inr h
  let D := StarSubalgebra.centralizer ℂ S
  have hD (T) : T ∈ D ↔ ∀ a ∈ S, Commute T a := by
    rw [show D = _ from rfl, StarSubalgebra.mem_centralizer_iff]
    exact ⟨fun h a ha => (h a ha).1.symm, fun h a ha => ⟨(h a ha).symm,(h _ (hs a ha)).symm⟩⟩
  have hFD (T) (h : T ∈ F) : T ∈ D := by
    apply (hD T).mpr
    rintro a (ha|ha)
    · exact commutant_iff.mp (hf T h).1 _ ha
    · exact (hf T h).2.2.2.2 _ ha
  have hF (p) (hp : star p = p) (hi : p*p = p) (hc : ∀ a ∈ S, Commute p a) : p ∈ F :=
    hm p (commutant_iff.mpr (fun _ h => hc _ (Or.inl h))) hp hi (fun _ h => hc _ (Or.inr h))
  refine ⟨z,hz,D,fun {T} ht => commutant_iff.mpr (fun _ ha => (hD T).mp ht _ (Or.inl ha)),?_,?_,?_⟩
  · intro d hd e he
    exact commute_of_projections S hs (fun p hp hi hc =>
      (hD d).mp hd _ (Or.inr (hF _ hp hi hc))) _ ((hD e).mp he)
  · intro p hp hc
    apply (hD p).mpr
    rintro a (ha|ha)
    · exact commutant_iff.mp hp _ ha
    · exact hc _ (hFD a ha)
  · intro d hd a ha
    let g : (H →L[ℂ] H) →L[ℂ] ℂ :=
      { toFun := fun T => ⟪z, T (a z)⟫_ℂ - ⟪z, a (T z)⟫_ℂ
        map_add' := by intros; simp [inner_add_right]; abel
        map_smul' := by intros; simp [inner_smul_right, mul_sub]
        cont := by fun_prop }
    have hg : g 1 = 0 := sub_self _
    have hp (p) (h : star p = p) (i : p*p = p) (hc : ∀ b ∈ S, Commute p b) : g p = 0 :=
      sub_eq_zero.mpr ((hf p (hF _ h i hc)).2.2.2.1 _ ha)
    exact sub_eq_zero.mp (vanish_of_projections S hs g hg hp d ((hD d).mp hd))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem masa_of_local [SeparableSpace H] {C : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : LocalCutProperty (commutantAlgebra C)) {x : H} (hx : ‖x‖ = 1) :
    HasCentralizedMASA (commutantAlgebra C) := by
  obtain ⟨z,hz,G,hg,ht⟩ := local_stable h hx
  obtain ⟨_,hf,hm⟩ := maximal_cuts hg ht
  exact masa_of_maximal_cuts hz hf hm

universe u

def LocalFactorCuts : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (C : StarSubalgebra ℂ (K →L[ℂ] K)),
    FactorImage (commutantAlgebra C) → SeparatingUnit (commutantAlgebra C) →
      LocalCutProperty (commutantAlgebra C)

theorem factor_masa_of_local (h : LocalFactorCuts.{u}) : SeparatingFactorMASA.{u} := by
  intro K _ _ _ _ C hf hs
  obtain ⟨_,hx,_⟩ := id hs
  exact masa_of_local (h K C hf hs) hx

theorem no_trace_of_local (h : LocalFactorCuts.{u}) : NoTraceStep.{u} :=
  no_trace_of_masa (factor_masa_of_local h)

theorem core_of_local (h : LocalFactorCuts.{u}) : SeparableCase.{u} :=
  core_after_large (no_trace_of_local h)

theorem main_of_local (h : LocalFactorCuts.{u}) : MainStatement.{u} :=
  main_after_large (no_trace_of_local h)

end PureSW
end