import SWStart.PairBound

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def Wide (D : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∃ s t : ℕ → H →L[ℂ] H, (∀ n, SplitPair (s n) (t n)) ∧
    (∀ n, s n ∈ D) ∧ (∀ n, t n ∈ D) ∧ ∀ x, Tendsto (fun n => s n x) atTop (𝓝 x)

variable {B : StarSubalgebra ℂ A} {τ : Rep A H} {m : ℕ} {v : Fin m → H →L[ℂ] H}

theorem enter_block (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (i : Fin m) {T : H →L[ℂ] H} (ht : T ∈ commutantAlgebra (B.map τ)) :
    v i*T*star (v i) ∈ blocks B τ (cuts v) := by
  let R := commutantAlgebra (B.map τ)
  have hi : star (v i) ∈ R := star_mem (hr i)
  apply blocks_iff.mpr
  refine ⟨R.mul_mem (R.mul_mem (hr i) ht) hi,?_⟩
  rintro _ ⟨j,rfl⟩
  have hc : Commute (v j*star (v j)) (v i*T*star (v i)) := by
    show v j*star (v j)*(v i*T*star (v i)) = v i*T*star (v i)*(v j*star (v j))
    by_cases he : j = i
    · subst j
      simp only [mul_assoc,← mul_assoc (star (v i)) (v i),hv.iso,one_mul]
    · rw [← mul_assoc,← mul_assoc,mul_assoc _ (star (v j)) (v i),hv.orth _ _ he,
        mul_zero,zero_mul,zero_mul,← mul_assoc,mul_assoc _ (star (v i)) (v j),
        hv.orth _ _ (Ne.symm he),mul_zero,zero_mul]
  exact ⟨hc,by rw [(range_partition hv).self j]; exact hc⟩

theorem wide_blocks (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hm : ShiftModel τ) : Wide (blocks B τ (cuts v)) := by
  let R := commutantAlgebra (B.map τ)
  let D := blocks B τ (cuts v)
  let e := sumRep hv (fun _ => StarAlgHom.id ℂ (H →L[ℂ] H))
  have em {T : H →L[ℂ] H} (ht : T ∈ R) : e T ∈ D := by
    change (∑ i, v i*T*star (v i)) ∈ D
    exact D.sum_mem (fun i _ => enter_block hv hr i ht)
  obtain ⟨u,w,h,ht,hu,hw⟩ := hm.pair
  have eum : u ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨a,_,rfl⟩
    exact hu a
  have ewm : w ∈ R := by
    apply commutant_iff.mpr
    rintro _ ⟨a,_,rfl⟩
    exact hw a
  let s (n : ℕ) := widen (w^n) u
  have es (n) : s n ∈ R := by
    have h₁ : w^n ∈ R := R.pow_mem ewm n
    have h₂ : star (w^n) ∈ R := star_mem h₁
    exact R.add_mem (R.sub_mem R.one_mem (R.mul_mem h₁ h₂)) (R.mul_mem (R.mul_mem h₁ eum) h₂)
  refine ⟨fun n => e (s n),fun n => e (w^n*w),?_,fun n => em (es n),
    fun n => em (R.mul_mem (R.pow_mem ewm n) ewm),?_⟩
  · intro n
    have hp : SplitPair (s n) (w^n*w) := split_widen h (iso_power h.right n)
    constructor
    · rw [← map_star,← map_mul,hp.left,map_one]
    · rw [← map_star,← map_mul,hp.right,map_one]
    · rw [← map_star,← map_mul,hp.orth,map_zero]
    · rw [← map_star,← map_star,← map_mul,← map_mul,← map_add,hp.total,map_one]
  · intro x
    have hh (i : Fin m) : Tendsto (fun n => (v i*s n*star (v i)) x)
        atTop (𝓝 ((v i*star (v i)) x)) :=
      (v i).continuous.continuousAt.tendsto.comp (widen_tendsto h ht (star (v i) x))
    have he := tendsto_finsetSum Finset.univ (fun i _ => hh i)
    rw [partition_sum_apply (range_partition hv)] at he
    change Tendsto (fun n => (∑ i, v i*s n*star (v i)) x) atTop (𝓝 x)
    simpa only [sum_apply] using he

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {B : StarSubalgebra ℂ A} {τ : Rep A H} {m : ℕ} {v : Fin m → H →L[ℂ] H}
    {Z Y : H →L[ℂ] H}

theorem block_compression (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hy : Y ∈ commutantAlgebra (blocks B τ (cuts v))) (i : Fin m) :
    star (v i)*Y*v i ∈ commutantAlgebra (commutantAlgebra (B.map τ)) := by
  apply commutant_iff.mpr
  intro T ht
  have he := (commutant_iff.mp hy _ (enter_block hv hr i ht)).eq
  show star (v i)*Y*v i*T = T*(star (v i)*Y*v i)
  calc
    _ = star (v i)*(Y*(v i*T*star (v i)))*v i := by simp only [mul_assoc,hv.iso,mul_one]
    _ = _ := by rw [he,← mul_assoc,← mul_assoc,← mul_assoc,hv.iso,one_mul];simp only [mul_assoc]

theorem qv_sum (hv : IsoPartition v) (Y : H →L[ℂ] H)
    (hc : ∀ i, Commute (v i*star (v i)) Y) (x : H) :
    ∑ i, qv (star (v i)*Y*v i) (star (v i) x) = qv Y x := by
  simp_rw [qv_pull]
  have h := congrArg (RCLike.re (K := ℂ)) (partition_form (range_partition hv) Y hc x)
  simpa only [map_sum,mul_apply_eq_comp,qv] using h

theorem adapted_bound (hv : IsoPartition v) (hr : ∀ i, v i ∈ commutantAlgebra (B.map τ))
    (hz : BothSigns (commutantAlgebra (B.map τ)) Z) (hf : FactorImage (B.map τ))
    (hw : Wide (blocks B τ (cuts v))) (hy : Y ∈ commutantAlgebra (blocks B τ (cuts v)))
    (hs : star Y = Y) (hd : ∀ x, Adapted B τ (cuts v) Z x → qv Y x ≤ 0)
    {x : H} (hx : x ∈ balancedVec Z) : qv Y x ≤ 0 := by
  let W (i : Fin m) := star (v i)*Y*v i
  have hW (i) : star (W i) = W i := by unfold W;rw [star_mul,star_mul,star_star,hs,mul_assoc]
  have hb : PairBound (commutantAlgebra (B.map τ)) Z W := by
    obtain ⟨s,t,h,hm,hn,_⟩ := hw
    intro i j a ha b hb he he' y
    have h₀ := hd _ (adapted_pair hv hr hz.self hz.mem (h 0) (hm 0) (hn 0) ha hb he he' i j y)
    unfold qv at h₀
    rw [map_add,← mul_apply_eq_comp Y,← mul_apply_eq_comp Y (t 0),
      (commutant_iff.mp hy _ (hm 0)).eq,(commutant_iff.mp hy _ (hn 0)).eq,
      mul_apply_eq_comp,mul_apply_eq_comp,ortho_inner (h 0).left (h 0).right (h 0).orth,
      map_add] at h₀
    unfold W
    rw [qv_pull,qv_pull]
    exact h₀
  obtain ⟨l,hl⟩ := pair_domination hz (commutant_factor (commutant_factor hf)) hb
    (block_compression hv hr hy) hW
  have hcy (i) : Commute (v i*star (v i)) Y := by
    have hm := enter_block hv hr i (commutantAlgebra (B.map τ)).one_mem
    rw [mul_one] at hm
    exact (commutant_iff.mp hy _ hm).symm
  have hcz (i) : Commute (v i*star (v i)) Z := by
    have hm : star (v i) ∈ commutantAlgebra (B.map τ) := star_mem (hr i)
    exact (commutant_iff.mp hz.mem _ ((commutantAlgebra (B.map τ)).mul_mem (hr i) hm)).symm
  have he (i) : star (v i)*Z*v i = Z := by
    rw [mul_assoc,(commutant_iff.mp hz.mem _ (hr i)).eq,← mul_assoc,hv.iso,one_mul]
  have he' : qv Z x = 0 := by
    unfold qv
    rw [inner_re_symm,show ⟪Z x,x⟫_ℂ = 0 from hx,map_zero]
  have hsum := qv_sum hv Z hcz x
  simp_rw [he] at hsum
  rw [← qv_sum hv Y hcy]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i (star (v i) x))
  rwa [← Finset.mul_sum,hsum,he',mul_zero] at h

end PureSW
end