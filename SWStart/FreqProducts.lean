import SWStart.FreqWindow

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem CentralAverage.left_zero (h : CentralAverage d a Y) (hx : ‖x‖=1)
    (hp : p ∈ freqB S x) (hc : p ∈ commutantAlgebra (freqB S x)) (he : p*a=0) :
    p*Y=0 := by
  have hm : star p*(p*Y) ∈ freqB S x := mul_mem (star_mem hp) (mul_mem hp h.mem)
  have hn : star p*(p*Y) ∈ commutantAlgebra (freqB S x) :=
    mul_mem (star_mem hc) (mul_mem hc h.comm)
  have ht := h.test _ ((d.center_iff hx hm).mpr hn)
  have hh (u : H →L[ℂ] H) : ⟪(star p*(p*Y)) x,u x⟫_ℂ=⟪(p*Y) x,(p*u) x⟫_ℂ := by
    rw [mul_apply_eq_comp,adj_pair,star_star,mul_apply_eq_comp p u]
  rw [hh,hh,he,zero_apply,inner_zero_right] at ht
  exact (azSystemOfStandard d).sep _ (freqB_sub (mul_mem hp h.mem))
    (inner_self_eq_zero.mp ht.symm)

theorem CentralAverage.square_zero (h : CentralAverage d (star a*a) Y) (hx : ‖x‖=1)
    (ha : a ∈ freqB S x) (hp : p ∈ freqB S x)
    (hc : p ∈ commutantAlgebra (freqB S x)) (he : p*Y=0) : p*a=0 := by
  have hm : star p*p ∈ freqB S x := mul_mem (star_mem hp) hp
  have hn : star p*p ∈ commutantAlgebra (freqB S x) := mul_mem (star_mem hc) hc
  have ht := h.test _ ((d.center_iff hx hm).mpr hn)
  have hh (u : H) : ⟪(star p*p) x,u⟫_ℂ=⟪p x,p u⟫_ℂ := by
    rw [mul_apply_eq_comp,adj_pair,star_star]
  rw [hh,hh,← mul_apply_eq_comp p Y,he,zero_apply,inner_zero_right,
    mul_apply_eq_comp,← mul_apply_eq_comp p (star a),
    (commutant_iff.mp hc _ (star_mem ha)).eq,mul_apply_eq_comp,← adj_pair,
    ← mul_apply_eq_comp a p,← (commutant_iff.mp hc _ ha).eq,← mul_apply_eq_comp] at ht
  exact (azSystemOfStandard d).sep _ (freqB_sub (mul_mem hp ha))
    (inner_self_eq_zero.mp ht)

theorem CentralAverage.left_ann (h : CentralAverage d a Y)
    (hb : b ∈ freqB S x) (hk : ∀ t, b (d.m.U t (a x))=0) :
    b*Y=0 := by
  have ht := radFreq_orbit_projection d.m.unitary
    (fun i j => ⟨i+j,(d.m.U_add d.dense_F i j).symm⟩) h.fix h.test
  apply (azSystemOfStandard d).sep _ (freqB_sub (mul_mem hb h.mem))
  have hs : Convex ℝ {u | b u=0} := by
    intro u hu v hv s t _ _ _
    change b (s • u+t • v)=0
    rw [map_add,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,
      show b u=0 from hu,show b v=0 from hv,smul_zero,smul_zero,add_zero]
  refine closure_minimal (t := {u | b u=0}) ?_
    (isClosed_eq b.continuous continuous_const) ht
  apply convexHull_min _ hs
  rintro _ ⟨i,rfl⟩
  exact hk i

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
/-- Extend a nonzero product on the right by a modular translate of its first factor so that the result remains nonzero. -/
theorem StandardModular.freq_extend (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (ha : a ∈ freqB S x) (hb : b ∈ freqB S x) (hn : b≠0)
    (hba : ∃ w ∈ freqB S x, b=a*w) :
    ∃ t, b*(d.m.U t*a*star (d.m.U t))≠0 := by
  by_contra! hzero
  have ha' : star a ∈ freqB S x := star_mem ha
  obtain ⟨Y,hY⟩ := d.average hx (show a*star a ∈ freqB S x from mul_mem ha ha')
    (by rw [star_mul,star_star])
  obtain ⟨Z,hZ⟩ := d.average hx (show star b*b ∈ freqB S x from mul_mem (star_mem hb) hb)
    (by rw [star_mul,star_star])
  have h₀ : b*Y=0 := by
    apply hY.left_ann hb
    intro t
    have ht : b*(d.m.U t*a)=0 := by
      have hh := congrArg (fun T => T*d.m.U t) (hzero t)
      rw [mul_assoc b,mul_assoc (d.m.U t*a),(d.m.unitary t).1,mul_one,zero_mul] at hh
      exact hh
    rw [mul_apply_eq_comp,← mul_apply_eq_comp (d.m.U t) a,← mul_apply_eq_comp b,ht,zero_apply]
  have hyz : Y*Z=0 := hZ.left_zero hx hY.mem hY.comm (by
    rw [← mul_assoc,(commutant_iff.mp hY.comm _ (star_mem hb)).eq,mul_assoc,
      (commutant_iff.mp hY.comm _ hb).eq,h₀,mul_zero])
  have hzy : Z*Y=0 := (commutant_iff.mp hZ.comm _ hY.mem).eq.trans hyz
  have hz : Z*star a=0 := by
    have hy : CentralAverage d (star (star a)*star a) Y := by rwa [star_star]
    exact hy.square_zero hx ha' hZ.mem hZ.comm hzy
  have haZ : a*Z=0 := by
    have hh := congrArg star hz
    rwa [star_mul,star_star,hZ.self,star_zero] at hh
  have hbZ : b*Z=0 := by
    obtain ⟨w,hw,he⟩ := hba
    rw [he,mul_assoc,← (commutant_iff.mp hZ.comm _ hw).eq,← mul_assoc,haZ,zero_mul]
  have hh := hZ.test (Z x) hZ.fix
  rw [mul_apply_eq_comp,← adj_pair,← mul_apply_eq_comp,hbZ,zero_apply,inner_zero_left] at hh
  have ht := hZ.freq_test
  rw [freq_qv_square,qv,inner_self_eq_zero.mp hh.symm,inner_zero_right,map_zero] at ht
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d hb hn))).ne ht

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
theorem FreqAvailable.neg (h : FreqAvailable d z s) (hz : FreqCenterProj (freqB S x) z) :
    FreqAvailable d z (-s) := by
  intro δ hδ
  obtain ⟨a,ha,hza,hne,hb⟩ := h δ hδ
  exact ⟨star a,star_mem ha,freqSupported_star hz ha hza,mt star_eq_zero.mp hne,
    azBandStar d.freq_system hδ.le ha hb⟩

theorem freqBand_shift {a : H →L[ℂ] H}
    (h : AzBand d.m (closedBall s δ) (a x)) (t : ℝ) :
    AzBand d.m (closedBall s δ) ((d.m.U t*a*star (d.m.U t)) x) := by
  have he : star (d.m.U t) x=x := by
    calc _ = star (d.m.U t) (d.m.U t x) := by rw [d.U_fixed]
         _ = _ := by rw [← mul_apply_eq_comp,(d.m.unitary _).1,one_apply_eq_self]
  rw [mul_apply_eq_comp,he,mul_apply_eq_comp]
  intro f hf
  rw [← mul_apply_eq_comp,← (d.m.comm d.dense_F t f).eq,mul_apply_eq_comp,h f hf,map_zero]

theorem FreqAvailable.mul_nat (h : FreqAvailable d z s) (hx : ‖x‖=1) (n : ℕ) :
    FreqAvailable d z (((n:ℝ)+1)*s) := by
  intro ε hε
  let ρ := ε/((n:ℝ)+1)
  have hρ : 0<ρ := by unfold ρ;positivity
  obtain ⟨a,ha,hza,hne,hb⟩ := h ρ hρ
  have H (k : ℕ) : ∃ b ∈ freqB S x, z*b=b ∧ b≠0 ∧ (∃ w ∈ freqB S x, b=a*w) ∧
      AzBand d.m (closedBall (((k:ℝ)+1)*s) (((k:ℝ)+1)*ρ)) (b x) := by
    induction k with
    | zero =>
      refine ⟨a,ha,hza,hne,⟨1,one_mem _,(mul_one _).symm⟩,?_⟩
      simpa only [Nat.cast_zero,zero_add,one_mul] using hb
    | succ k ih =>
      obtain ⟨b,hb',hzb,hbn,hw,hB⟩ := ih
      obtain ⟨t,ht⟩ := d.freq_extend hx ha hb' hbn hw
      let c := d.m.U t*a*star (d.m.U t)
      have hc : c ∈ freqB S x := d.stable_conjugate t _ ha
      refine ⟨b*c,mul_mem hb' hc,by rw [← mul_assoc,hzb],ht,?_,?_⟩
      · obtain ⟨w,hw,he⟩ := hw
        exact ⟨w*c,mul_mem hw hc,by rw [he,mul_assoc]⟩
      · rw [Nat.cast_succ,add_mul ((k:ℝ)+1) 1,add_mul ((k:ℝ)+1) 1 ρ,one_mul,one_mul]
        exact azBandMove d.freq_system (by positivity) hρ.le hb' hB (freqBand_shift hb t)
  obtain ⟨b,hb',hzb,hbn,_,hB⟩ := H n
  have he : ((n:ℝ)+1)*ρ=ε := mul_div_cancel₀ _ (by positivity)
  rw [he] at hB
  exact ⟨b,hb',hzb,hbn,hB⟩

end PureSW
end
