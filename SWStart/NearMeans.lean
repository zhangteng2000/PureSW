import SWStart.UniformDetection

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {G : Set (H →L[ℂ] H)} {x y z w : H} {s t : ℝ}

/-- Finitely many midpoint averages. Every leaf moves x by less than t. -/
inductive NearMeans (G : Set (H →L[ℂ] H)) (x y : H) (t : ℝ) : H → Prop
  | act (u : H →L[ℂ] H) (hu : u ∈ G) (hx : dist (u x) x < t) : NearMeans G x y t (u y)
  | half {a b} (ha : NearMeans G x y t a) (hb : NearMeans G x y t b) :
      NearMeans G x y t ((1/2 : ℂ) • (a+b))

omit [CompleteSpace H] in
theorem NearMeans.mono (h : NearMeans G x y s z) (h' : s ≤ t) :
    NearMeans G x y t z := by
  induction h with
  | act u hu hx => exact .act _ hu (hx.trans_le h')
  | half _ _ ha hb => exact .half ha hb

omit [CompleteSpace H] in
theorem NearMeans.mul (h : NearMeans G x y s z)
    (hg : ∀ a ∈ G, ∀ b ∈ G, a*b ∈ G)
    {u : H →L[ℂ] H} (hu : u ∈ G) (hi : ∀ v : H, ‖u v‖ = ‖v‖)
    (hx : dist (u x) x < t) : NearMeans G x y (t+s) (u z) := by
  induction h with
  | act v hv h =>
    refine NearMeans.act (u*v) (hg _ hu _ hv) ?_
    rw [mul_apply_eq_comp,add_comm]
    apply (dist_triangle _ (u x) _).trans_lt
    apply add_lt_add _ hx
    rwa [dist_eq_norm,← map_sub,hi,← dist_eq_norm]
  | half _ _ ha hb =>
    rw [map_smul,map_add]
    exact .half ha hb

omit [CompleteSpace H] in
theorem sq_midpoint (a b : H) :
    4*‖(1/2 : ℂ) • (a+b)‖^2 + (dist a b)^2 = 2*‖a‖^2 + 2*‖b‖^2 := by
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat,dist_eq_norm,mul_pow,
    norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)]
  ring

omit [CompleteSpace H] in
theorem NearMeans.bound (h : NearMeans G x y t z) {r : ℝ} (_hr : 0 ≤ r)
    (hh : ∀ u ∈ G, dist (u x) x < t → dist (u y) y ≤ r) : dist z y ≤ r := by
  induction h with
  | act u hu hx => exact hh _ hu hx
  | @half a b _ _ ha hb =>
    have he : (1/2 : ℂ) • (a+b)-y = (1/2 : ℂ) • ((a-y)+(b-y)) := by module
    rw [dist_eq_norm,he,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    rw [dist_eq_norm] at ha hb
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (by linarith only [ha,hb])

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {G : Set (H →L[ℂ] H)} {x y z w : H} {s t : ℝ}

def MeanFloors (G : Set (H →L[ℂ] H)) (x y : H) : Set ℝ :=
  {r | ∃ t : ℝ, 0 < t ∧ ∀ v, NearMeans G x y t v → r ≤ ‖v‖^2}

omit [CompleteSpace H] in
theorem mean_extremal (h1 : (1 : H →L[ℂ] H) ∈ G) (x y : H) :
    ∃ m : ℝ, (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      ∀ v, NearMeans G x y t v → m-ε ≤ ‖v‖^2) ∧
      ∀ t : ℝ, 0 < t → ∃ v, NearMeans G x y t v ∧ ‖v‖^2 < m+t := by
  let S := MeanFloors G x y
  have he : S.Nonempty := ⟨0,1,one_pos,fun _ _ => sq_nonneg _⟩
  have hb : BddAbove S := by
    refine ⟨‖y‖^2,?_⟩
    rintro r ⟨t,ht,h⟩
    exact h _ (.act 1 h1 (by simpa using ht))
  refine ⟨sSup S,?_,?_⟩
  · intro ε hε
    obtain ⟨r,⟨t,ht,h⟩,hr⟩ := exists_lt_of_lt_csSup he (sub_lt_self (sSup S) hε)
    exact ⟨t,ht,fun _ hu => hr.le.trans (h _ hu)⟩
  · intro t ht
    by_contra! hn
    have hm : sSup S+t ∈ S := ⟨t,ht,hn⟩
    exact (not_lt.mpr (le_csSup hb hm)) (lt_add_of_pos_right _ ht)

omit [CompleteSpace H] in
theorem mean_nearby (hv : NearMeans G x y t z) (hw : NearMeans G x y t w)
    {m ε : ℝ} (he : 0 < ε)
    (hb : ∀ v, NearMeans G x y t v → m-ε^2/16 ≤ ‖v‖^2)
    (hz : ‖z‖^2 < m+ε^2/16) (hw' : ‖w‖^2 < m+ε^2/16) :
    dist z w < ε := by
  have h : (dist z w)^2 < ε^2 := by
    linarith only [hb _ (hv.half hw),sq_midpoint z w,hz,hw',sq_pos_of_pos he]
  exact (sq_lt_sq₀ dist_nonneg he.le).mp h

def StableVec (G : Set (H →L[ℂ] H)) (x z : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ u ∈ G, dist (u x) x < t → dist (u z) z < ε

theorem stable_mean (h1 : (1 : H →L[ℂ] H) ∈ G)
    (hm : ∀ a ∈ G, ∀ b ∈ G, a*b ∈ G) (hi : ∀ a ∈ G, ∀ v : H, ‖a v‖ = ‖v‖)
    (x y : H) :
    ∃ z, StableVec G x z ∧ ∀ ε : ℝ, 0 < ε →
      ∃ v, NearMeans G x y ε v ∧ dist v z < ε := by
  obtain ⟨m,hb,ha⟩ := mean_extremal h1 x y
  choose f hf hf' using fun n => ha _ (stageTol_pos n)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, stageTol n < ε := by
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop k] with n hn
    unfold stageTol
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr : (k:ℝ)+1 ≤ n+1)).trans_lt hk
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨t,ht,hl⟩ := hb (ε^2/16) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((he t ht).and (he (ε^2/16) (by positivity)))
    refine ⟨N,fun n hn k hk => ?_⟩
    exact mean_nearby ((hf n).mono (hN n hn).1.le) ((hf k).mono (hN k hk).1.le) hε hl
      ((hf' n).trans (by linarith only [(hN n hn).2]))
      ((hf' k).trans (by linarith only [(hN k hk).2]))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,?_,?_⟩
  · intro ε hε
    obtain ⟨t,ht,hl⟩ := hb ((ε/2)^2/16) (by positivity)
    refine ⟨t/2,half_pos ht,?_⟩
    intro u hu hux
    obtain ⟨n,hnt,hnm,hnz⟩ := ((he (t/2) (half_pos ht)).and
      ((he ((ε/2)^2/16) (by positivity)).and
        (Metric.tendsto_nhds.mp hz (ε/4) (by positivity)))).exists
    have huf : NearMeans G x y t (u (f n)) :=
      ((hf n).mul hm hu (hi _ hu) hux).mono (by linarith only [hnt])
    have hfn : ‖f n‖^2 < m+(ε/2)^2/16 := (hf' n).trans (by linarith only [hnm])
    have hb' := mean_nearby huf ((hf n).mono (by linarith only [hnt,ht]))
      (half_pos hε) hl (by rw [hi u hu]; exact hfn) hfn
    have hd : dist (u z) (u (f n)) = dist (f n) z := by
      rw [dist_eq_norm,← map_sub,hi u hu,← dist_eq_norm,dist_comm]
    exact (dist_triangle4 _ (u (f n)) (f n) _).trans_lt (by linarith only [hd,hb',hnz])
  · intro ε hε
    obtain ⟨n,hn,hn'⟩ := ((he ε hε).and (Metric.tendsto_nhds.mp hz ε hε)).exists
    exact ⟨f n,(hf n).mono hn.le,hn'⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

variable {u v : H →L[ℂ] H}

def PairedActions (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {w | ∃ u ∈ R, u ∈ unitary (H →L[ℂ] H) ∧ ∃ v ∈ commutantAlgebra R,
    v ∈ unitary (H →L[ℂ] H) ∧ w = u*v}

theorem paired_one : (1 : H →L[ℂ] H) ∈ PairedActions R :=
  ⟨1,R.one_mem,one_mem _,1,(commutantAlgebra R).one_mem,one_mem _,(one_mul _).symm⟩

theorem paired_mul : ∀ a ∈ PairedActions R, ∀ b ∈ PairedActions R, a*b ∈ PairedActions R := by
  rintro _ ⟨u,hu,hu',v,hv,hv',rfl⟩ _ ⟨u',hu₁,hu₂,v',hv₁,hv₂,rfl⟩
  refine ⟨u*u',R.mul_mem hu hu₁,mul_mem hu' hu₂,v*v',
    (commutantAlgebra R).mul_mem hv hv₁,mul_mem hv' hv₂,?_⟩
  rw [mul_assoc,← mul_assoc v,(commutant_iff.mp hv u' hu₁).eq,mul_assoc,mul_assoc]

theorem paired_norm : ∀ w ∈ PairedActions R, ∀ y, ‖w y‖ = ‖y‖ := by
  rintro _ ⟨u,_,hu,v,_,hv,rfl⟩
  exact unitary_preserves_norm (mul_mem hu hv)

theorem paired_image {w} (hw : w ∈ PairedActions R)
    (hd : d ∈ R) (hs : star d = d) (hn : ‖d‖ ≤ 1) :
    ∃ a ∈ R, star a = a ∧ ‖a‖ ≤ 1 ∧ ∀ x, w (d x) = a (w x) := by
  obtain ⟨u,hu,hu',v,hv,_,rfl⟩ := hw
  refine ⟨u*d*star u,R.mul_mem (R.mul_mem hu hd) (show star u ∈ R from star_mem hu),?_,?_,?_⟩
  · rw [star_mul,star_mul,star_star,hs,mul_assoc]
  · rw [CStarRing.norm_mul_mem_unitary _ (star_unitary_mem hu'),
      CStarRing.norm_mem_unitary_mul _ hu']
    exact hn
  · intro x
    suffices u*v*d = u*d*star u*(u*v) from DFunLike.congr_fun this x
    rw [mul_assoc, (commutant_iff.mp hv d hd).eq,mul_assoc (u*d),
      ← mul_assoc (star u),hu'.1,one_mul,mul_assoc]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

variable {u v : H →L[ℂ] H}

def RealImage (R : StarSubalgebra ℂ (H →L[ℂ] H)) (x z : H) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ a ∈ R, star a = a ∧ ‖a‖ ≤ 1 ∧ dist z (a x) < t

def BalancedPairs (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ x : H, ‖x‖ = 1 → ∀ z : H, RealImage R x z → StableVec (PairedActions R) x z →
    ∀ a ∈ R, ⟪z,a x⟫_ℂ = ⟪x,a z⟫_ℂ

theorem paired_mean_image {t : ℝ} {z : H}
    (h : NearMeans (PairedActions R) x (d x) t z)
    (hd : d ∈ R) (hs : star d = d) (hn : ‖d‖ ≤ 1) :
    ∃ a ∈ R, star a = a ∧ ‖a‖ ≤ 1 ∧ dist z (a x) < t := by
  induction h with
  | act w hw hx =>
    obtain ⟨a,ha,hs',hn',he⟩ := paired_image hw hd hs hn
    refine ⟨a,ha,hs',hn',?_⟩
    rw [he]
    exact (clm_dist_contract hn' _ _).trans_lt hx
  | @half y z _ _ hy hz =>
    obtain ⟨a,ha,hs',hn',he⟩ := hy
    obtain ⟨b,hb,hs'',hn'',he'⟩ := hz
    refine ⟨(1/2 : ℂ) • (a+b), R.smul_mem (R.add_mem ha hb) _,?_,?_,?_⟩
    · simp [star_smul,star_add,hs',hs'']
    · rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
      linarith only [norm_add_le a b,hn',hn'']
    · rw [smul_apply,add_apply,dist_eq_norm,← smul_sub,
        show y+z-(a x+b x) = (y-a x)+(z-b x) by abel,
        norm_smul,norm_div,norm_one,Complex.norm_ofNat]
      rw [dist_eq_norm] at he he'
      linarith only [norm_add_le (y-a x) (z-b x),he,he']

theorem paired_centre (x : H) (hd : d ∈ R) (hs : star d = d) (hn : ‖d‖ ≤ 1) :
    ∃ z : H, RealImage R x z ∧ StableVec (PairedActions R) x z ∧
      ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, 0 < t →
        (∀ w ∈ PairedActions R, dist (w x) x < t → dist (w (d x)) (d x) ≤ r) →
        dist z (d x) ≤ r := by
  obtain ⟨z,hz,hv⟩ := stable_mean (paired_one (R := R)) paired_mul paired_norm x (d x)
  refine ⟨z,?_,hz,?_⟩
  · intro t ht
    obtain ⟨w,hw,he⟩ := hv _ (half_pos ht)
    obtain ⟨a,ha,ha',ha'',hw'⟩ := paired_mean_image hw hd hs hn
    exact ⟨a,ha,ha',ha'',(dist_triangle _ w _).trans_lt (by linarith only [dist_comm z w,he,hw'])⟩
  · intro r hr t ht he
    by_contra! h
    obtain ⟨w,hw,hwz⟩ := hv _ (lt_min ht (sub_pos.mpr h))
    have hw' : NearMeans (PairedActions R) x (d x) t w := hw.mono (min_le_left _ _)
    have hh := hw'.bound hr he
    linarith only [dist_triangle z w (d x),dist_comm z w,hh,
      hwz.trans_le (min_le_right _ _)]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

variable {p d s t : H →L[ℂ] H} {x : H}

variable {u v : H →L[ℂ] H}

theorem signal_bound (hx : ‖x‖ = 1) (hs : star d = d) {z : H}
    {a : H →L[ℂ] H} (he : ⟪z,a x⟫_ℂ = ⟪x,a z⟫_ℂ) :
    CutSignal x d a ≤ 2*‖a‖*dist z (d x) := by
  have h₁ : ‖⟪d x,a x⟫_ℂ - ⟪z,a x⟫_ℂ‖ ≤ ‖a‖*dist z (d x) := by
    rw [← inner_sub_left,dist_comm,dist_eq_norm,mul_comm]
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [hx] using a.le_opNorm x
  have h₂ : ‖⟪x,a z⟫_ℂ - ⟪x,a (d x)⟫_ℂ‖ ≤ ‖a‖*dist z (d x) := by
    rw [← inner_sub_right,← map_sub,dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact a.le_opNorm _)
  have hv : ⟪x,(d*a) x⟫_ℂ = ⟪d x,a x⟫_ℂ := by rw [adj_pair,hs,mul_apply_eq_comp]
  unfold CutSignal
  rw [hv,mul_apply_eq_comp]
  rw [he] at h₁
  have ht := dist_triangle ⟪d x,a x⟫_ℂ ⟪x,a z⟫_ℂ ⟪x,a (d x)⟫_ℂ
  simp only [dist_eq_norm] at ht
  exact ht.trans
    (by linarith only [h₁,h₂])

theorem pair_gap (h : BalancedPairs R) (hx : ‖x‖ = 1)
    (hd : d ∈ R) (hs : star d = d) (hn : ‖d‖ ≤ 1)
    {a : H →L[ℂ] H} (ha : a ∈ R) {r : ℝ} (hr : 0 < r)
    (hg : 2*‖a‖*r < CutSignal x d a) {t : ℝ} (ht : 0 < t) :
    ∃ w ∈ PairedActions R, dist (w x) x < t ∧ r < dist (w (d x)) (d x) := by
  obtain ⟨z,hz,hs',hv⟩ := paired_centre x hd hs hn
  have hb := signal_bound hx hs (h _ hx z hz hs' _ ha)
  by_contra! h'
  exact (not_le.mpr hg) (hb.trans (mul_le_mul_of_nonneg_left (hv r hr.le t ht h') (by positivity)))

end PureSW
end