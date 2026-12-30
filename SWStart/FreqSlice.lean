import SWStart.FreqCenter
import SWStart.MvNLimit

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
def freqAux (B : StarSubalgebra ℂ (H →L[ℂ] H)) :=
  commutantAlgebra (B ⊓ commutantAlgebra B)

theorem freqAux_mem (ha : a ∈ B) (hc : a ∈ commutantAlgebra B) :
    a ∈ commutantAlgebra (freqAux B) :=
  commutant_iff.mpr (fun b hb => (commutant_iff.mp hb _ ⟨ha,hc⟩).symm)

theorem freqAux_elim (hB : ∃ T, B = StarSubalgebra.centralizer ℂ T)
    (h : a ∈ commutantAlgebra (freqAux B)) : a ∈ B ∧ a ∈ commutantAlgebra B := by
  have hl (b) (hb : b ∈ commutantAlgebra B) : Commute a b :=
    commutant_iff.mp h _ (commutant_iff.mpr (fun c hc => commutant_iff.mp hb _ hc.1))
  constructor
  · obtain ⟨T,rfl⟩ := hB
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro b hb
    have hm : b ∈ commutantAlgebra (StarSubalgebra.centralizer ℂ T) :=
      commutant_iff.mpr (fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hc _ hb).1)
    exact ⟨(hl _ hm).eq.symm,(hl _ (star_mem hm)).eq.symm⟩
  · exact commutant_iff.mpr (fun b hb => commutant_iff.mp h _
      (commutant_iff.mpr (fun c hc => (commutant_iff.mp hc.2 _ hb).symm)))

theorem FreqCenterProj.mvn (h : FreqCenterProj B p) : MvNProj (freqAux B) p :=
  ⟨freqAux_mem h.mem h.com,h.sa,h.sq⟩

theorem freq_center_of_mvn (hB : ∃ T, B = StarSubalgebra.centralizer ℂ T)
    (h : MvNProj (freqAux B) p) : FreqCenterProj B p :=
  ⟨(freqAux_elim hB h.mem).1,(freqAux_elim hB h.mem).2,h.sa,h.sq⟩

theorem FreqCenterProj.sub (hz : FreqCenterProj B z)
    (hp : FreqCenterProj B p) (h : z*p=p) : FreqCenterProj B (z-p) :=
  ⟨B.sub_mem hz.mem hp.mem,(commutantAlgebra B).sub_mem hz.com hp.com,
    (hz.mvn.sub hp.mvn h).sa,(hz.mvn.sub hp.mvn h).sq⟩

theorem FreqCenterProj.add (hp : FreqCenterProj B p)
    (hq : FreqCenterProj B q) (h : p*q=0) : FreqCenterProj B (p+q) :=
  ⟨B.add_mem hp.mem hq.mem,(commutantAlgebra B).add_mem hp.com hq.com,
    by rw [star_add,hp.sa,hq.sa],
    by rw [add_mul,mul_add,mul_add,hp.sq,hq.sq,h,hq.mvn.orth hp.mvn h,zero_add,add_zero]⟩

theorem FreqCenterProj.mul (hp : FreqCenterProj B p)
    (hq : FreqCenterProj B q) : FreqCenterProj B (p*q) :=
  ⟨B.mul_mem hp.mem hq.mem,(commutantAlgebra B).mul_mem hp.com hq.com,
    by rw [star_mul,hp.sa,hq.sa,hq.commutes hp.mem],
    by rw [← mul_assoc,mul_assoc p q,hq.commutes hp.mem,← mul_assoc,hp.sq,mul_assoc,hq.sq]⟩

theorem freq_zero (B : StarSubalgebra ℂ (H →L[ℂ] H)) :
    FreqCenterProj B 0 := ⟨zero_mem _,zero_mem _,star_zero _,zero_mul _⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
theorem freq_top {X : H →L[ℂ] H} (hx : 0<qv X x) :
    ∃ c : ℝ, 0<c ∧ (∃ v, c*‖v‖^2<qv X v) ∧ ∀ w, qv X w≤2*c*‖w‖^2 := by
  let E := {t : ℝ | ∃ v, t*‖v‖^2<qv X v}
  have hb : BddAbove E := by
    refine ⟨‖X‖,?_⟩
    rintro t ⟨v,hv⟩
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_right hh.le (sq_nonneg ‖v‖)
    exact (not_lt_of_ge (((le_abs_self _).trans (qv_abs X v)).trans ht)) hv
  let u := qv X x / (‖x‖^2+1)
  have hu : 0<u := div_pos hx (by positivity)
  have he : u ∈ E := by
    refine ⟨x,?_⟩
    have hh : u*(‖x‖^2+1)=qv X x := div_mul_cancel₀ _ (by positivity)
    linarith
  have hs : 0<sSup E := hu.trans_le (le_csSup hb he)
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_lt_csSup (s := E) ⟨u,he⟩ (half_lt_self hs)
  refine ⟨c,by linarith,hc,?_⟩
  intro w
  by_contra! hh
  have ht : 2*c ∈ E := ⟨w,hh⟩
  linarith [le_csSup hb ht]

theorem freq_qv_add (a b : H →L[ℂ] H) (x : H) :
    qv (a+b) x=qv a x+qv b x := by
  simp only [qv,add_apply,inner_add_right,map_add]

theorem freq_qv_square (a : H →L[ℂ] H) (x : H) :
    qv (star a*a) x=‖a x‖^2 := by
  rw [← qv_one,← qv_pull,mul_one]

theorem freq_qv_zero (x : H) : qv 0 x=0 := by simp [qv]

theorem freq_qv_bound (hs : star Y=Y)
    (h : ∀ w, 0≤qv Y w ∧ qv Y w≤2*‖w‖^2) : ‖Y‖≤4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  have hd : qv Y (w+Y w)-qv Y (w-Y w)=4*‖Y w‖^2 := by
    have ht : qv Y (w+Y w)-qv Y (w-Y w)=
        2*(qv (star Y*Y) w+qv (star Y*Y) w) := by
      rw [qv,qv,qv,mul_apply_eq_comp,hs]
      simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
        inner_sub_right,adj_pair Y,hs]
      ring
    rw [ht,freq_qv_square]
    ring
  have hh : ‖w+Y w‖^2=‖w‖^2+2*qv Y w+‖Y w‖^2 := norm_add_sq (𝕜 := ℂ) _ _
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hd,hh,(h (w+Y w)).2,(h (w-Y w)).1,(h w).2,sq_nonneg ‖w‖]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
theorem freq_slice (hB : ∃ T, B=StarSubalgebra.centralizer ℂ T)
    (hp : FreqCenterProj B p) (hY : Y ∈ B) (hY' : Y ∈ commutantAlgebra B)
    (hs : star Y=Y) (hpos : 0<qv Y (p x)) :
    ∃ f, FreqCenterProj B f ∧ p*f=f ∧ f≠0 ∧
      ∃ c : ℝ, 0<c ∧ ∀ w, c*‖f w‖^2 ≤ qv Y (f w) ∧
        qv Y (f w) ≤ 2*c*‖f w‖^2 := by
  let X := star p*Y*p
  have hm : X ∈ commutantAlgebra (freqAux B) :=
    mul_mem (mul_mem (star_mem hp.mvn.mem) (freqAux_mem hY hY')) hp.mvn.mem
  have hX : star X=X := by unfold X;rw [star_mul,star_mul,star_star,hs,mul_assoc]
  have hq (w : H) : qv X w=qv Y (p w) := qv_pull _ _ _
  obtain ⟨c,hc,⟨u,hu⟩,hb⟩ := freq_top
    (show 0<qv X x by rwa [hq])
  let Z := X-c • (1 : H →L[ℂ] H)
  have hZ : Z ∈ commutantAlgebra (freqAux B) := by
    unfold Z
    rw [← Complex.coe_smul]
    exact (commutantAlgebra (freqAux B)).sub_mem hm
      ((commutantAlgebra (freqAux B)).smul_mem (one_mem _) _)
  have hZ' : star Z=Z := by unfold Z;rw [star_sub,hX,star_smul,star_trivial,star_one]
  have he (w : H) : qv Z w=qv X w-c*‖w‖^2 := by unfold Z;rw [qv_sub,qv_smul,qv_one]
  obtain ⟨f,hf,hfs,hfi,hne,⟨t,ht,hl⟩,_⟩ :=
    positive_slice hZ hZ' (show 0<qv Z u by rw [he]; exact sub_pos.mpr hu)
  have Hf := freq_center_of_mvn hB (p := f) ⟨hf,hfs,hfi⟩
  have ha (w : H) : c*‖f w‖^2≤qv X (f w) := by
    have hh := hl w
    rw [he] at hh
    linarith [mul_nonneg ht.le (sq_nonneg ‖f w‖)]
  have hpf : p*f=f := by
    apply ContinuousLinearMap.ext
    intro w
    have h₀ : p (f (w-p w))=0 := by
      rw [← mul_apply_eq_comp,hp.commutes Hf.mem,mul_apply_eq_comp,
        p.map_sub,← mul_apply_eq_comp,hp.sq,sub_self,map_zero]
    have hh := ha (w-p w)
    rw [hq,h₀,show qv Y 0=0 by simp [qv]] at hh
    have he' : f (w-p w)=0 := by
      by_contra hne'
      exact (not_lt_of_ge hh) (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne')))
    rw [f.map_sub,← mul_apply_eq_comp,Hf.commutes hp.mem] at he'
    exact (sub_eq_zero.mp he').symm
  refine ⟨f,Hf,hpf,hne,c,hc,?_⟩
  intro w
  have ht' : qv X (f w)=qv Y (f w) := by rw [hq,← mul_apply_eq_comp,hpf]
  rw [← ht']
  exact ⟨ha w,hb _⟩

end PureSW
end
