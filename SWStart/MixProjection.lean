import SWStart.StableCentre
import SWStart.RadMixLimit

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

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}

variable {m : StandardModular R x}


variable {I J : Set ℝ}


theorem NearMeans.finite_pair {t : ℝ} (hh : NearMeans (PairedActions R) x y t z) :
    ∃ (K : Type) (_ : Fintype K) (u : K → PairOps H) (w : K → ℝ),
      (∀ i, goodPair R (u i)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, dist (actionPair x (u i)) x < t) ∧ (∑ i, w i • actionPair y (u i))=z := by
  induction hh with
  | act T hT ht =>
    obtain ⟨a,ha,hu,b,hb,hv,rfl⟩ := hT
    exact ⟨Unit,inferInstance,fun _ => (a,b),fun _ => 1,
      fun _ => ⟨ha,hu,hb,hv⟩,fun _ => zero_le_one,by simp,fun _ => ht,by simp [actionPair]⟩
  | @half v w _ _ hv hw =>
    obtain ⟨K,hK,u,p,hu,hp,hp₁,ht,hv'⟩ := hv
    obtain ⟨L,hL,b,q,hb,hq,hq₁,ht',hw'⟩ := hw
    refine ⟨K ⊕ L,inferInstance,Sum.elim u b,
      Sum.elim (fun i => (1/2)*p i) (fun i => (1/2)*q i),?_,?_,?_,?_,?_⟩
    · rintro (i|j)
      · exact hu i
      · exact hb j
    · rintro (i|j)
      · exact mul_nonneg (by norm_num) (hp i)
      · exact mul_nonneg (by norm_num) (hq j)
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,hp₁,hq₁]
      norm_num
    · rintro (i|j)
      · exact ht i
      · exact ht' j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_smul,← Finset.smul_sum,hv',hw',← smul_add]
    rw [← Complex.coe_smul]
    norm_num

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

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}

variable {m : StandardModular R x}


variable {I J : Set ℝ}


def MixApprox (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) (a : H →L[ℂ] H)
    (t : ℝ) (b : H →L[ℂ] H) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (u : K → PairOps H) (w : K → ℝ),
      (∀ i, goodPair R (u i)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, dist (actionPair x (u i)) x < t) ∧
      (∑ i, w i • ((u i).1*a*star (u i).1))=b

theorem goodPair.conjugate_gap {u : PairOps H} (hu : goodPair R u) (ha : a ∈ R)
    (ht : dist (actionPair x u) x < t) :
    ‖(u.1*a*star u.1) x-actionPair (a x) u‖ ≤ ‖a‖ * t := by
  have hi : (u.1*a*star u.1) (actionPair x u)=actionPair (a x) u := by
    unfold actionPair
    rw [← mul_apply_eq_comp,← mul_assoc,mul_assoc (u.1*a),hu.2.1.1,mul_one,
      mul_assoc,← (commutant_iff.mp hu.2.2.1 _ ha).eq,← mul_assoc,mul_apply_eq_comp]
  rw [← hi,← map_sub]
  apply ((u.1*a*star u.1).le_opNorm _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (star_unitary_mem hu.2.1),
    CStarRing.norm_mem_unitary_mul _ hu.2.1,← dist_eq_norm,dist_comm]
  exact mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)

theorem MixApprox.control (hm : MixApprox R x a t b) (ha : a ∈ R) :
    b ∈ R ∧ ‖b‖≤‖a‖ := by
  obtain ⟨K,hK,u,w,hu,hw,hw',_,rfl⟩ := hm
  constructor
  · apply (R.sum_mem _)
    intro i _
    rw [← Complex.coe_smul]
    exact R.smul_mem (R.mul_mem (R.mul_mem (hu i).1 ha) (show star (u i).1 ∈ R from star_mem (hu i).1)) _
  apply (norm_sum_le _ _).trans_eq
  simp only [norm_smul,Real.norm_of_nonneg (hw _),
    CStarRing.norm_mul_mem_unitary _ (star_unitary_mem (hu _).2.1),
    CStarRing.norm_mem_unitary_mul _ (hu _).2.1,← Finset.sum_mul,hw',one_mul]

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

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}

variable {m : StandardModular R x}


variable {I J : Set ℝ}


theorem mix_on_vector (ha : a ∈ R) (ht : 0<t) :
    ∃ b, MixApprox R x a t b ∧
      ‖b x - stableProjection R x (a x)‖ ≤ (‖a‖+1)*t := by
  obtain ⟨y,hy,he⟩ := stable_mean (paired_one (R := R)) paired_mul paired_norm x (a x)
  rw [stable_mean_projection hy he]
  obtain ⟨z,hz,hzy⟩ := he t ht
  obtain ⟨K,hK,u,w,hu,hw,hw',hg,he'⟩ := hz.finite_pair
  refine ⟨_,⟨K,hK,u,w,hu,hw,hw',hg,rfl⟩,?_⟩
  let b := ∑ i, w i • ((u i).1*a*star (u i).1)
  have hl : ‖b x-z‖ ≤ ‖a‖*t := by
    unfold b
    rw [← he',ContinuousLinearMap.sum_apply,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, w i * (‖a‖*t) := by
        apply Finset.sum_le_sum
        intro i _
        rw [smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left ((hu i).conjugate_gap ha (hg i)) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hw',one_mul]
  change ‖b x-y‖ ≤ _
  rw [← dist_eq_norm] at hl ⊢
  apply (dist_triangle _ z _).trans
  rw [add_mul,one_mul]
  exact add_le_add hl hzy.le

theorem mix_sequence (ha : a ∈ R) (x : H) :
    ∃ f : ℕ → H →L[ℂ] H, (∀ n : ℕ, MixApprox R x a (1/((n:ℝ)+1)) (f n)) ∧
      Tendsto (fun n => f n x) atTop (𝓝 (stableProjection R x (a x))) := by
  have h (n : ℕ) := mix_on_vector (x:=x) ha (show 0<1/((n:ℝ)+1) by positivity)
  choose f hf hn using h
  refine ⟨f,hf,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (‖a‖+1)
  rw [mul_zero] at ht
  exact squeeze_zero (fun n => norm_nonneg _) hn ht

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

variable {D F : H →L[ℂ] H}

variable {C E : H →L[ℂ] H}

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

variable {u v w e : H →L[ℂ] H} {r s K L : ℝ}

variable {f g : ℕ → H →L[ℂ] H}

variable {B : StarSubalgebra ℂ (H →L[ℂ] H)} {j : ModConj H}

local notation "𝓜" => StarSubalgebra.centralizer ℂ S
local notation "𝓑" => stableAlgebra 𝓜 x

variable {t p q : ℝ}

variable {m : StandardModular R x}


variable {I J : Set ℝ}


theorem mix_strong (hc : OrbitDense (commutantAlgebra R) x)
    (hb : b ∈ R) (hm : ∀ n, f n ∈ R) (hn : ∀ n, ‖f n‖ ≤ K)
    (ht : Tendsto (fun n => f n x) atTop (𝓝 (b x))) (y : H) :
    Tendsto (fun n => f n y) atTop (𝓝 (b y)) := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hn 0)
  let T (n : ℕ) := f n - b
  have hx : Tendsto (fun n => T n x) atTop (𝓝 0) := by
    simpa only [T,sub_apply,sub_self] using ht.sub_const (b x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply DenseRange.induction_on hc (p := fun z => Tendsto (fun n => T n z)
    atTop (𝓝 0)) y
  · apply strong_zero_closed (C := K+‖b‖+1) (by positivity)
    filter_upwards with n
    intro z
    apply ((T n).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (hn n) le_rfl).trans
      (le_add_of_nonneg_right zero_le_one))
  intro c
  have hh := (c.val.continuous.tendsto 0).comp hx
  rw [map_zero] at hh
  apply hh.congr'
  filter_upwards with n
  exact DFunLike.congr_fun (commutant_iff.mp c.property _ (R.sub_mem (hm n) hb)).eq x

theorem mix_norm (hc : OrbitDense (commutantAlgebra R) x)
    (hb : b ∈ R) (hm : ∀ n, f n ∈ R) (hn : ∀ n, ‖f n‖ ≤ K)
    (ht : Tendsto (fun n => f n x) atTop (𝓝 (b x))) : ‖b‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hn 0))
  intro y
  apply le_of_tendsto (mix_strong hc hb hm hn ht y).norm
  filter_upwards with n
  exact ((f n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _))

end PureSW
end
