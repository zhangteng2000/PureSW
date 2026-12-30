import SWStart.StableAlgebra
import SWStart.Conjugate

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem NearMeans.stable_inner {δ t : ℝ} (h : NearMeans (PairedActions R) x y t z)
    {v : H} (hv : ∀ w ∈ PairedActions R, dist (w x) x < t → dist (w v) v < δ) :
    ‖⟪v,y-z⟫_ℂ‖ ≤ δ * ‖y‖ := by
  induction h with
  | act u hu hx =>
    have hunit : u ∈ unitary (H →L[ℂ] H) := by
      obtain ⟨a,_,ha,b,_,hb,rfl⟩ := hu
      exact mul_mem ha hb
    have he : ⟪u v,u y⟫_ℂ = ⟪v,y⟫_ℂ := by
      rw [adj_pair u,← mul_apply_eq_comp,hunit.1,one_apply_eq_self]
    rw [inner_sub_right,← he,← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    rw [paired_norm _ hu,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hv _ hu hx).le (norm_nonneg _)
  | @half a b _ _ ha hb =>
    rw [show y - (1/2:ℂ) • (a+b) = (1/2:ℂ) • ((y-a)+(y-b)) by module,
      inner_smul_right,inner_add_right,norm_mul]
    norm_num
    linarith only [norm_add_le ⟪v,y-a⟫_ℂ ⟪v,y-b⟫_ℂ,ha,hb]

theorem stable_mean_projection (hz : StableVec (PairedActions R) x z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ w, NearMeans (PairedActions R) x y ε w ∧ dist w z < ε) :
    stableProjection R x y = z := by
  unfold stableProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal (show z ∈ stableSpace R x from hz)
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change StableVec (PairedActions R) x v at hv
  by_contra hn
  have he := norm_pos_iff.mpr hn
  let δ := ‖⟪v,y-z⟫_ℂ‖ / (‖v‖ + ‖y‖ + 1)
  have hδ : 0 < δ := div_pos he (by positivity)
  obtain ⟨t,ht,ht'⟩ := hv δ hδ
  obtain ⟨w,hw,hz'⟩ := h _ (lt_min ht hδ)
  have hw' := (hw.mono (min_le_left _ _)).stable_inner ht'
  have hh : ‖⟪v,w-z⟫_ℂ‖ ≤ ‖v‖*δ := by
    apply (norm_inner_le_norm _ _).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hz'.le.trans (min_le_right _ _)) (norm_nonneg _)
  have hd : δ * (‖v‖ + ‖y‖ + 1) = ‖⟪v,y-z⟫_ℂ‖ := div_mul_cancel₀ _ (by positivity)
  have H := norm_add_le ⟪v,y-w⟫_ℂ ⟪v,w-z⟫_ℂ
  rw [← inner_add_right,sub_add_sub_cancel] at H
  nlinarith only [hw',hh,hd,H,hδ]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem stable_projection_sa_one {d : H →L[ℂ] H}
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (hd : d ∈ StarSubalgebra.centralizer ℂ S) (hs : star d = d) (hn : ‖d‖ ≤ 1) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ b ∈ stableAlgebra R x, star b = b ∧ ‖b‖ ≤ 1 ∧ stableProjection R x (d x) = b x := by
  intro R
  obtain ⟨z,hz,hv⟩ := stable_mean (paired_one (R := R)) paired_mul paired_norm x (d x)
  have h : RealImage R x z := by
    intro t ht
    obtain ⟨w,hw,he⟩ := hv _ (half_pos ht)
    obtain ⟨a,ha,ha',ha'',hw'⟩ := paired_mean_image hw hd hs hn
    exact ⟨a,ha,ha',ha'',(dist_triangle _ w _).trans_lt (by linarith only [dist_comm z w,he,hw'])⟩
  obtain ⟨b,hb,hb₁,hb₂,rfl⟩ := realImage_exact h
  exact ⟨b,(stableAlgebra_iff hc).mpr ⟨hb,hz,by rwa [hb₁]⟩,hb₁,hb₂,
    stable_mean_projection hz hv⟩

theorem stable_projection_sa
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) (hs : star a = a) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ b ∈ stableAlgebra R x, star b = b ∧ stableProjection R x (a x) = b x := by
  intro R
  by_cases h₀ : ‖a‖ = 0
  · exact ⟨0,(stableAlgebra R x).zero_mem,star_zero _,by rw [norm_eq_zero.mp h₀];simp⟩
  let c := (‖a‖ : ℂ)
  have hne : c ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  have e : star c = c := Complex.conj_ofReal _
  have ht : star (c⁻¹ • a) = c⁻¹ • a := by rw [star_smul,star_inv₀,e,hs]
  have hn : ‖c⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul,norm_inv,show ‖c‖ = ‖a‖ by simp [c],inv_mul_cancel₀ h₀]
  obtain ⟨b,hb,hb₁,_,he⟩ := stable_projection_sa_one hc (R.smul_mem ha c⁻¹) ht hn
  refine ⟨c • b,(stableAlgebra R x).smul_mem hb c,by rw [star_smul,e,hb₁],?_⟩
  rw [smul_apply,← he,← map_smul,← smul_apply,smul_inv_smul₀ hne]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem stable_expectation
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (ha : a ∈ StarSubalgebra.centralizer ℂ S) :
    let R := StarSubalgebra.centralizer ℂ S
    ∃ b ∈ stableAlgebra R x,
      stableProjection R x (a x) = b x ∧ stableProjection R x (star a x) = star b x := by
  intro R
  obtain ⟨u,hu,v,hv,hs,ht,rfl⟩ := sa_decompose ha
  obtain ⟨p,hp,hp',he⟩ := stable_projection_sa hc hu hs
  obtain ⟨q,hq,hq',hf⟩ := stable_projection_sa hc hv ht
  refine ⟨p+Complex.I • q,(stableAlgebra R x).add_mem hp ((stableAlgebra R x).smul_mem hq _),
    ?_,?_⟩
  · rw [add_apply,smul_apply,map_add,map_smul,he,hf,add_apply,smul_apply]
  · rw [star_add,star_smul,hs,ht,add_apply,smul_apply,map_add,map_smul,he,hf,star_add,
        star_smul,hp',hq',add_apply,smul_apply]

theorem balance_of_stable_center
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (hz : ∀ b ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x, Commute a b)
    (hb : b ∈ StarSubalgebra.centralizer ℂ S) : ⟪star a x,b x⟫_ℂ = ⟪x,b (a x)⟫_ℂ := by
  let R := StarSubalgebra.centralizer ℂ S
  let P := stableProjection R x
  have h (a) (ha : a ∈ stableAlgebra R x) : P (a x) = a x :=
    Submodule.starProjection_eq_self_iff.mpr (stableAlgebra_vec hc ha)
  obtain ⟨c,hc',he,hf⟩ := stable_expectation hc hb
  calc
    _ = ⟪star a x,c x⟫_ℂ := by
      rw [← he,← stableProjection_star R x,← adj_pair (stableProjection R x),h _ (star_mem ha)]
    _ = ⟪star c x,a x⟫_ℂ := by
      rw [adj_pair (star a),adj_pair (star c),star_star,star_star,← mul_apply_eq_comp a,
        (hz c hc').eq,mul_apply_eq_comp]
    _ = _ := by rw [← hf,adj_pair (stableProjection R x),stableProjection_star,h _ ha,
      adj_pair (star b),star_star]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped RealSpace ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem defect_of_balance (ha : a ∈ R) (hs : star a = a)
    (h : ∀ b ∈ R, ⟪a x,b x⟫_ℂ = ⟪x,b (a x)⟫_ℂ) : saDefect R x (a x) = 0 := by
  have hp : saProject R x (Complex.I • a x) = 0 := by
    have e : ∀ b ∈ R, star b = b → ⟪b x,Complex.I • a x⟫_ℝ = ⟪b x,(0 : H →L[ℂ] H) x⟫_ℝ := by
      intro b hb ht
      have hi : (⟪b x,a x⟫_ℂ).im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        rw [inner_conj_symm,h _ hb,adj_pair b,ht]
      rw [zero_apply,inner_zero_right,real_inner_eq_re_inner ℂ,inner_smul_right]
      exact (Complex.I_mul_re _).trans (by rw [hi,neg_zero])
    simpa using sa_project_characterize R.zero_mem (star_zero _) e
  have hf : flipPlane (saProject R x) (a x) = 0 := by
    change -(Complex.I • saProject R x (Complex.I • a x)) = 0
    rw [hp,smul_zero,neg_zero]
  rw [saDefect_eq,hf,add_zero,saProject_fixed x ha hs,sub_self]

theorem StandardModular.center_sa_iff
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (hx : ‖x‖ = 1)
    (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x) (hs : star a = a) :
    saDefect (StarSubalgebra.centralizer ℂ S) x (a x) = 0 ↔
      ∀ b ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x, Commute a b := by
  refine ⟨fun h _ hb => d.stable_commute hx ha.1 h hb,fun h => defect_of_balance ha.1 hs ?_⟩
  intro b hb
  simpa only [hs] using balance_of_stable_center d.codense ha h hb

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexStarModule
variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : H}
variable {a b : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}

variable {z : H}

theorem az_recovery : AzRecovery H := azConjugate

theorem standard_modular
    (hd : OrbitDense (StarSubalgebra.centralizer ℂ S) x)
    (hc : OrbitDense (commutantAlgebra (StarSubalgebra.centralizer ℂ S)) x) :
    Nonempty (StandardModular (StarSubalgebra.centralizer ℂ S) x) :=
  standard_modular_of_recovery az_recovery hd hc

universe u

def StableAbelian : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (S : Set (K →L[ℂ] K)) (x : K), ‖x‖ = 1 →
    let R := StarSubalgebra.centralizer ℂ S
    ∀ (_ : StandardModular R x), ∀ a ∈ stableAlgebra R x, star a = a →
      ∀ b ∈ stableAlgebra R x, Commute a b

theorem pairs_of_stable_abelian (h : StableAbelian.{u}) : PairSymmetry.{u} := by
  apply pair_symmetry_of_standard
  intro K _ _ _ _ S R x hx hd hc z hz ht a ha
  obtain ⟨d⟩ := standard_modular (S := S) (x := x) hd hc
  obtain ⟨b,hb,hs,_,rfl⟩ := realImage_exact hz
  have he : b ∈ stableAlgebra R x :=
    (stableAlgebra_iff hc).mpr ⟨hb,ht,by rwa [hs]⟩
  exact d.balance_of_defect hb hs ((d.center_sa_iff hx he hs).mpr (h K S x hx d b he hs)) ha

theorem no_trace_of_stable_abelian (h : StableAbelian.{u}) : NoTraceStep.{u} :=
  no_trace_of_pairs (pairs_of_stable_abelian h)

theorem core_of_stable_abelian (h : StableAbelian.{u}) : SeparableCase.{u} :=
  core_of_pairs (pairs_of_stable_abelian h)

theorem main_of_stable_abelian (h : StableAbelian.{u}) : MainStatement.{u} :=
  main_of_pairs (pairs_of_stable_abelian h)

end PureSW
end
