import SWStart.PacketLocal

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

universe uJ

/-- Packets from the ambient algebra, with a bound only on the weak limit
of the row sum after averaging. -/
theorem StandardModular.rad_packet_mix_wot
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∃ δ : ℝ, 0 < δ ∧ ∀ (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
      (∀ T ∈ R, RadMixLimit R x T (E T)) →
      (∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
        (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i)) →
      ∀ (J : Type uJ) [Fintype J] (r : J → ℝ)
      (y u : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ R) → (∀ i, u i ∈ R) →
      (∀ i, FreqLink B d.j x e (r i)⁻¹ a (u i)) →
      (∀ i, ∃ K f, RadNormal B d.j x e (r i)⁻¹ K f) →
      ‖∑ i, star (y i)*e*y i‖ ≤ C →
      (∀ (f : J → ℕ → H →L[ℂ] H), (∀ i, ∃ K, RadNormal B d.j x e (r i)⁻¹ K (f i)) →
        ∃ (l : Filter ℕ) (_ : l.NeBot) (w : H →L[ℂ] H), l ≤ atTop ∧ ‖w‖ ≤ C ∧
          RadWOT l (fun n => E (∑ i, (f i n*y i)*star (f i n*y i))) w) →
      (∑ i, ‖radFreq d.j (r i) x (y i)‖^2) ≤ δ →
      (∑ i, ‖e ((y i*a-u i*y i) x)‖^2) < ε := by
  intro R B
  obtain ⟨t,ht,htest⟩ := d.rad_commutator_mix hx ha C (half_pos hε)
  refine ⟨t/2,half_pos ht,?_⟩
  intro E hE hlin J _ r y u hr hy hu hlink hf hc hw hs
  choose K f h using hf
  obtain ⟨l,hl,w,hfa,hn,hwot⟩ := hw f (fun i => ⟨K i,h i⟩)
  have hB : B ≤ R := fun _ hi => hi.1
  let F (n : ℕ) (i : J) := f i n*y i
  have hc' : RadWOT l (fun n => ∑ i, star (F n i)*F n i) (∑ i, star (y i)*e*y i) :=
    RadWOT.sum (f := fun n i => star (F n i)*F n i)
      (fun i => ((h i).balanced_column (y i)).mono hfa)
  have h' := htest E hE hlin J ℕ l F (fun n i => R.mul_mem (hB ((h i).mem n)) (hy i)) _ _ hc hn hc' hwot
  have hsum : Tendsto (fun n => ∑ i, ‖radFreq d.j 1 x (F n i)‖^2) l
      (𝓝 (∑ i, ‖e (radFreq d.j (r i) x (y i))‖^2)) :=
    (tendsto_finsetSum Finset.univ (fun i _ =>
      d.rad_balanced_freq (h i) hB he (hr i) (hy i))).mono_left hfa
  have hle : (∑ i, ‖e (radFreq d.j (r i) x (y i))‖^2) < t :=
    lt_of_le_of_lt ((Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (he.norm_point _) 2).trans hs) (half_lt_self ht)
  have hlim : Tendsto (fun n => ∑ i, ‖(F n i*a-a*F n i) x‖^2) l
      (𝓝 (∑ i, ‖e ((y i*a-u i*y i) x)‖^2)) :=
    (tendsto_finsetSum Finset.univ (fun i _ =>
      (h i).balanced_commutator d.codense hB he ha.1 (hu i) (hlink i) (y i))).mono_left hfa
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto hlim
  filter_upwards [h',hsum.eventually_lt tendsto_const_nhds hle] with n hn hm
  exact (hn hm.le).le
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

variable {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

omit [DecidableEq ι] in
theorem rad_packet_mean_sum
    (hlin : ∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
      (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i))
    (w : ι → ℝ) (T : ι → H →L[ℂ] H) (h : ∀ i, T i ∈ R) :
    E (∑ i, w i • T i) = ∑ i, w i • E (T i) := by
  let e := (Fintype.equivFin ι).symm
  exact (congrArg E (e.sum_comp (fun i => w i • T i))).symm.trans
    ((hlin _ (w ∘ e) (T ∘ e) (fun i => h _)).trans (e.sum_comp (fun i => w i • E (T i))))

theorem RadNormal.balanced_mean (h : RadNormal B j x e r⁻¹ K v)
    (hc : OrbitDense (commutantAlgebra R) x) (hB : B ≤ R)
    (he : RadCentralProj B e) (hr : 0 < r)
    (hb : b ∈ R) (hw : w ∈ R) (hs : e*w = w)
    (hmem : ∀ T ∈ R, E T ∈ B)
    (hmul : ∀ f ∈ B, ∀ T ∈ R, E (f*T*star f) = f*E T*star f)
    (hl : FreqLink B j x e r (E (b*star b)) w) :
    RadWOT atTop (fun n => E ((v n*b) * star (v n*b))) (r^2 • w) := by
  have h' := h.adjoint he (inv_pos.mpr hr)
  rw [inv_inv] at h'
  have ht : b*star b ∈ R := R.mul_mem hb (show star b ∈ R from star_mem hb)
  refine ((hl.sandwich hc hB (hB (hmem _ ht)) hw hs h').smul_real (r^2)).congr ?_
  intro n
  rw [star_mul,← mul_assoc (v n*b),mul_assoc (v n) b,hmul _ (h.mem n) _ ht]
  simp only [star_smul,star_trivial,star_star,smul_mul_assoc,mul_smul_comm,
    mul_assoc,smul_smul]
  rw [← sq,inv_pow,mul_inv_cancel₀ (by positivity),one_smul]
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

universe uJ

/-- The ambient-algebra estimate with the row squares tested after averaging. -/
theorem StandardModular.rad_packet_mean
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∃ δ : ℝ, 0 < δ ∧ ∀ (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
      (∀ T ∈ R, RadMixLimit R x T (E T)) →
      (∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
        (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i)) →
      (∀ T ∈ R, E T ∈ B) →
      (∀ f ∈ B, ∀ T ∈ R, E (f*T*star f) = f*E T*star f) →
      ∀ (J : Type uJ) [Fintype J] (r : J → ℝ)
      (y u v : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ R) →
      (∀ i, u i ∈ R) → (∀ i, v i ∈ R) → (∀ i, e*v i=v i) →
      (∀ i, FreqLink B d.j x e (r i)⁻¹ a (u i)) →
      (∀ i, FreqLink B d.j x e (r i) (E (y i*star (y i))) (v i)) →
      (∀ i, ∃ K f, RadNormal B d.j x e (r i)⁻¹ K f) →
      ‖∑ i, star (y i)*e*y i‖ ≤ C → ‖∑ i, (r i)^2 • v i‖ ≤ C →
      (∑ i, ‖radFreq d.j (r i) x (y i)‖^2) ≤ δ →
      (∑ i, ‖e ((y i*a-u i*y i) x)‖^2) < ε := by
  intro R B
  obtain ⟨δ,hd,ht⟩ := d.rad_packet_mix_wot hx ha he C hε
  refine ⟨δ,hd,?_⟩
  intro E hE hlin hmem hmul J _ r y u v hr hy hu hv hs hl hl' hf hc hw hδ
  have hB : B ≤ R := fun _ hi => hi.1
  refine ht E hE hlin J r y u hr hy hu hl hf hc ?_ hδ
  intro f h
  choose K hK using h
  refine ⟨atTop,inferInstance,_,le_rfl,hw,?_⟩
  let T (n : ℕ) (i : J) := (f i n*y i)*star (f i n*y i)
  have hT (n : ℕ) (i : J) : T n i ∈ R := by
    have hfi : f i n*y i ∈ R := R.mul_mem (hB ((hK i).mem n)) (hy i)
    exact R.mul_mem hfi (show star (f i n*y i) ∈ R from star_mem hfi)
  have hrow : RadWOT atTop (fun n => ∑ i, E (T n i)) (∑ i, (r i)^2 • v i) :=
    RadWOT.sum (f := fun n i => E (T n i))
      (fun i => (hK i).balanced_mean d.codense hB he (hr i) (hy i) (hv i) (hs i) hmem hmul (hl' i))
  refine hrow.congr fun n => ?_
  simpa only [one_smul] using
    (rad_packet_mean_sum hlin (fun _ => 1) (T n) (hT n)).symm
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

theorem RadCentralProj.rad_packet_col_bound (he : RadCentralProj B e)
    (f : ι → H →L[ℂ] H) :
    ‖∑ i, star (f i)*e*f i‖ ≤ ‖∑ i, star (f i)*f i‖ := by
  classical
  let A := ∑ i, star (f i)*f i
  have h : (∑ i, star (f i)*e*f i) = ∑ i, star (e*f i)*(e*f i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul,he.self,mul_assoc (star (f i)) e (e*f i),← mul_assoc e,he.idem,mul_assoc]
  rw [h]
  apply radOperatorNorm _ (norm_nonneg _)
  intro y
  have hh : (∑ i, ‖f i y‖^2) = qv A y := by
    simp only [A,qv,sum_apply,inner_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_apply_eq_comp,← adj_pair,inner_self_eq_norm_sq])
  calc
    (∑ i, ‖(e*f i) y‖^2) ≤ ∑ i, ‖f i y‖^2 :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_apply_eq_comp]
        exact pow_le_pow_left₀ (norm_nonneg _) (he.norm_point _) _
    _ = qv A y := hh
    _ ≤ ‖y‖ * ‖A y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖y‖^2 := by ring

theorem RadCentralProj.rad_packet_row_bound (he : RadCentralProj B e)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hlin : ∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
      (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i))
    (hbound : ∀ T ∈ R, ‖E T‖ ≤ ‖T‖)
    (r : ι → ℝ) (f : ι → H →L[ℂ] H) (hf : ∀ i, f i ∈ R) :
    ‖∑ i, (r i)^2 • (e*E (f i*star (f i)))‖ ≤ ‖∑ i, (r i)^2 • (f i*star (f i))‖ := by
  let T (i : ι) := f i*star (f i)
  have hT (i : ι) : T i ∈ R := R.mul_mem (hf i)
    (show star (f i) ∈ R from star_mem (hf i))
  have hs : (∑ i, (r i)^2 • T i) ∈ R := R.sum_mem fun i _ => by
    rw [← Complex.coe_smul]
    exact R.smul_mem (hT i) _
  have hh := hbound _ hs
  rw [rad_packet_mean_sum hlin _ _ hT] at hh
  conv_lhs => simp only [← mul_smul_comm,← Finset.mul_sum]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (projection_contracts he.self he.idem)).trans hh)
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

universe uJ

theorem FreqLink.rad_compress (hl : FreqLink B j x e r a b) (he : RadCentralProj B e) :
    FreqLink B j x e r a (e*b) := by
  intro K ε hε
  obtain ⟨δ,hd,ht⟩ := hl K ε hε
  refine ⟨δ,hd,?_⟩
  intro T hT hs hK hδ
  rw [← mul_assoc,← (he.comm T hT).eq,hs]
  exact ht T hT hs hK hδ

/-- When all positive multipliers have identity links, the packet estimate
holds for ambient operators with the ordinary weighted row bound. -/
theorem StandardModular.rad_packet_identity
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖ = 1) (ha : a ∈ stableAlgebra (StarSubalgebra.centralizer ℂ S) x)
    (he : RadCentralProj (stableAlgebra (StarSubalgebra.centralizer ℂ S) x) e)
    (C : ℝ) (hε : 0 < ε) :
    let R := StarSubalgebra.centralizer ℂ S
    let B := stableAlgebra R x
    ∀ (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
      (∀ T ∈ R, RadMixLimit R x T (E T)) →
      (∀ (M : Type) [Fintype M] (c : M → ℝ) (T : M → H →L[ℂ] H),
        (∀ i, T i ∈ R) → E (∑ i, c i • T i) = ∑ i, c i • E (T i)) →
      (∀ T ∈ R, E T ∈ B) →
      (∀ f ∈ B, ∀ T ∈ R, E (f*T*star f) = f*E T*star f) →
      (∀ T ∈ R, ‖E T‖ ≤ ‖T‖) →
      (∀ t : ℝ, 0 < t → ∀ b ∈ B, FreqLink B d.j x e t b b) →
      (∀ t : ℝ, 0 < t → ∃ K f, RadNormal B d.j x e t K f) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type uJ) [Fintype J] (r : J → ℝ)
        (y : J → H →L[ℂ] H), (∀ i, 0 < r i) → (∀ i, y i ∈ R) →
        ‖∑ i, star (y i)*y i‖ ≤ C → ‖∑ i, (r i)^2 • (y i*star (y i))‖ ≤ C →
        (∑ i, ‖radFreq d.j (r i) x (y i)‖^2) ≤ δ →
        (∑ i, ‖e ((y i*a-a*y i) x)‖^2) < ε := by
  intro R B E hE hlin hmem hmul hbound hl hn
  obtain ⟨δ,hd,ht⟩ := d.rad_packet_mean hx ha he C hε
  refine ⟨δ,hd,?_⟩
  intro J _ r y hr hy hc hw hδ
  have hb (i : J) : E (y i*star (y i)) ∈ B := hmem _
    (R.mul_mem (hy i) (show star (y i) ∈ R from star_mem (hy i)))
  have hv (i : J) : e*E (y i*star (y i)) ∈ B := B.mul_mem he.mem (hb i)
  exact ht E hE hlin hmem hmul J r y (fun _ => a) (fun i => e*E (y i*star (y i)))
    hr hy (fun _ => ha.1) (fun i => (hv i).1) (fun i => by rw [← mul_assoc,he.idem])
    (fun i => hl _ (inv_pos.mpr (hr i)) _ ha)
    (fun i => (hl _ (hr i) _ (hb i)).rad_compress he)
    (fun i => hn _ (inv_pos.mpr (hr i)))
    ((he.rad_packet_col_bound y).trans hc)
    ((he.rad_packet_row_bound hlin hbound r y hy).trans hw) hδ
end PureSW
end
