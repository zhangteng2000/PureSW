import SWStart.PairDetection

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)} {p d : H →L[ℂ] H} {z : H}

/-- There is a corner whose identity fixes z. The vector state need only be tracial on that corner. -/
def CornerTraceVector (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∃ p ∈ R, star p = p ∧ p*p = p ∧ ∃ z : H, ‖z‖ = 1 ∧ p z = z ∧
    ∀ a ∈ R, ∀ b ∈ R, ⟪z,(p*a*p) ((p*b*p) z)⟫_ℂ = ⟪z,(p*b*p) ((p*a*p) z)⟫_ℂ

theorem preserves_of_fixed (hs : star p = p) (hz : p z = z) :
    PreservesVectorState R z p := by
  intro a _
  rw [← show ⟪p z,a z⟫_ℂ = ⟪z,p (a z)⟫_ℂ by rw [adj_pair,hs],hz]

theorem corner_coeff (hs : star p = p) (hz : p z = z) (he : Commute d p)
    (a : H →L[ℂ] H) :
    ⟪z,(p*d*p) ((p*a*p) z)⟫_ℂ = ⟪z,d (a z)⟫_ℂ ∧
    ⟪z,(p*a*p) ((p*d*p) z)⟫_ℂ = ⟪z,a (d z)⟫_ℂ := by
  have hh (v : H) : ⟪z,p v⟫_ℂ = ⟪z,v⟫_ℂ :=
    calc
      _ = ⟪p z,v⟫_ℂ := by rw [adj_pair,hs]
      _ = _ := by rw [hz]
  have hc (v : H) : d (p v) = p (d v) := DFunLike.congr_fun he.eq v
  have hx : p (d z) = d z := by rw [← hc,hz]
  constructor <;> simp only [mul_apply_eq_comp,hh,hz,hx,hc]

theorem maximal_of_corner_trace (h : CornerTraceVector R) :
    ∃ z : H, ‖z‖ = 1 ∧ ∃ F, JointCuts R z F ∧
      ∀ d ∈ R, star d = d → d*d = d → (∀ q ∈ F, Commute d q) → d ∈ F := by
  obtain ⟨p,hp,hs,hi,z,hz,hfix,ht⟩ := h
  have hj : JointCuts R z {p} := by
    rintro q (rfl : q = p)
    exact ⟨hp,hs,hi,preserves_of_fixed hs hfix,by simp⟩
  refine ⟨z,hz,maximal_cuts hj ?_⟩
  intro d hd _ _ he a ha
  have hh := corner_coeff hs hfix (he p (mem_singleton _)) a
  exact hh.1.symm.trans ((ht _ hd _ ha).trans hh.2)

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exclude_commutant_trace_corner (B : StarSubalgebra ℂ A) (τ : Rep A H)
    (hin : FactorInputs B τ) :
    ¬ CornerTraceVector (commutantAlgebra (B.map (copiesRep τ))) := by
  let _ : IsClosed (B : Set A) := hin.1
  intro h
  obtain ⟨z,hz,F,hF,hm⟩ := maximal_of_corner_trace h
  apply exclude_restriction_family B τ hin hz
  refine ⟨F,?_,?_,fun p hp => (hF p hp).2.2.2.1⟩
  · intro p hp
    obtain ⟨hr,hs,hi,_,hc⟩ := hF p hp
    refine ⟨hs,hi,?_,hc⟩
    intro b
    exact commutant_iff.mp hr _ ⟨b.val,b.property,rfl⟩
  · intro p hs hi hr hc
    apply hm p _ hs hi hc
    apply commutant_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hr _ hb

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {x z : H} {d : H →L[ℂ] H}

theorem contraction_wot {f : ℕ → H →L[ℂ] H} (hn : ∀ n, ‖f n‖ ≤ 1) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      ∀ x y : H, Tendsto (fun n => ⟪x,f n y⟫_ℂ) alongNat (𝓝 ⟪x,T y⟫_ℂ) := by
  obtain ⟨L,hL,hl⟩ := weak_limit_maps (A := ℂ) (fun n a => a • f n)
    (fun n a => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hn n))
    (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
  exact ⟨L 1,(L.le_opNorm _).trans (by rw [norm_one,mul_one]; exact hL),
    fun a b => by simpa using hl 1 a b⟩

theorem wot_centralizer {S : Set (H →L[ℂ] H)}
    {f : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hf : ∀ n, f n ∈ StarSubalgebra.centralizer ℂ S)
    (hl : ∀ x y : H, Tendsto (fun n => ⟪x,f n y⟫_ℂ) alongNat (𝓝 ⟪x,T y⟫_ℂ)) :
    T ∈ StarSubalgebra.centralizer ℂ S := by
  have comm (a : H →L[ℂ] H) (hc : ∀ n, a*f n = f n*a) : a*T = T*a := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    have he (b : H →L[ℂ] H) : ⟪w,(a*b) v⟫_ℂ = ⟪star a w,b v⟫_ℂ := by
      rw [adj_pair,star_star,mul_apply_eq_comp]
    rw [he,mul_apply_eq_comp]
    apply tendsto_nhds_unique_of_eventuallyEq (hl (star a w) v) (hl w (a v))
    exact Eventually.of_forall fun n => by dsimp only; rw [← he,hc n,mul_apply_eq_comp]
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  exact ⟨comm _ fun n => ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hf n) _ ha).1,
    comm _ fun n => ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hf n) _ ha).2⟩

theorem realImage_exact {S : Set (H →L[ℂ] H)}
    (h : RealImage (StarSubalgebra.centralizer ℂ S) x z) :
    ∃ a ∈ StarSubalgebra.centralizer ℂ S, star a = a ∧ ‖a‖ ≤ 1 ∧ z = a x := by
  choose f hf hs hn he using fun n => h _ (stageTol_pos n)
  obtain ⟨T,hT,hl⟩ := contraction_wot hn
  refine ⟨T,wot_centralizer hf hl,?_,hT,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    have he' (a : H →L[ℂ] H) : ⟪w,star a v⟫_ℂ = star ⟪v,a w⟫_ℂ := by
      rw [← adj_pair,Complex.star_def,inner_conj_symm]
    rw [he']
    apply tendsto_nhds_unique_of_eventuallyEq (hl v w).star (hl w v)
    exact Eventually.of_forall fun n => by dsimp only; rw [← he',hs n]
  · have ht : Tendsto (fun n => f n x) atTop (𝓝 z) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop k] with n hn'
      rw [dist_comm]
      exact (he n).trans ((one_div_le_one_div_of_le (by positivity)
        (by gcongr : (k:ℝ)+1 ≤ n+1)).trans_lt hk)
    apply ext_inner_left ℂ
    intro w
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x := w)).inner (ht.mono_left (show alongNat ≤ atTop from
        Ultrafilter.of_le _))) (hl w x)

end PureSW
end