import SWStart.FreqSlice

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
abbrev freqB (S : Set (H →L[ℂ] H)) (x : H) :=
  stableAlgebra (StarSubalgebra.centralizer ℂ S) x

theorem freqB_center (S : Set (H →L[ℂ] H)) (x : H) :
    ∃ T, freqB S x=StarSubalgebra.centralizer ℂ T :=
  ⟨_,stableAlgebra_centralizer S x⟩

theorem freqB_sub (ha : a ∈ freqB S x) : a ∈ StarSubalgebra.centralizer ℂ S := ha.1

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

theorem FreqCenterProj.flow (hp : FreqCenterProj (freqB S x) p) (hx : ‖x‖=1)
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (s : ℝ) (v : H) :
    d.m.U s (p v)=p (d.m.U s v) := by
  have ht := (d.center_iff hx hp.mem).mpr hp.com
  have hk := (d.operator_iff (freqB_sub hp.mem)).mp ht s
  have hu : d.m.U s*p=p*d.m.U s := by
    have hh := congrArg (fun T => T*d.m.U s) hk
    rw [mul_assoc (d.m.U s*p),(d.m.unitary s).1,mul_one] at hh
    exact hh
  exact DFunLike.congr_fun hu v

theorem FreqCenterProj.conj (hp : FreqCenterProj (freqB S x) p) (hx : ‖x‖=1)
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) : d.j.J (p x)=p x := by
  have ht := (d.center_iff hx hp.mem).mpr hp.com
  have hh := d.mirror_fixed (freqB_sub hp.mem) ((d.fixed_iff _).mp ht)
  rwa [hp.sa] at hh

theorem FreqCenterProj.project (hp : FreqCenterProj (freqB S x) p) (hx : ‖x‖=1)
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x) (ha : a ∈ freqB S x)
    (r : ℝ) : p (radFreq d.j r x a)=radFreq d.j r x (p*a) := by
  have hc := commutant_iff.mp
    (d.mirror_left (star a) (star_mem (freqB_sub ha))) p (freqB_sub hp.mem)
  have hh : p (d.j.J (star a x))=d.j.J (star (p*a) x) := by
    have he := DFunLike.congr_fun hc.eq.symm x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,d.j.apply,d.j.apply,d.fixed,hp.conj hx d] at he
    rw [star_mul,hp.sa,mul_apply_eq_comp]
    exact he
  rw [radFreq,radFreq,map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,hh,
    mul_apply_eq_comp]

theorem freq_sep (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (ha : a ∈ freqB S x) (hne : a≠0) : a x≠0 := by
  intro he
  apply hne
  apply ContinuousLinearMap.ext
  intro w
  apply DenseRange.induction_on d.codense (p := fun v => a v=0) w
    (isClosed_eq a.continuous continuous_const)
  intro b
  rw [← mul_apply_eq_comp,(commutant_iff.mp b.property _ (freqB_sub ha)).eq.symm,
    mul_apply_eq_comp,he,map_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
def freqSquare (a : H →L[ℂ] H) := star a*a+a*star a

theorem freqSquare_mem (ha : a ∈ B) : freqSquare a ∈ B :=
  add_mem (mul_mem (star_mem ha) ha) (mul_mem ha (star_mem ha))

theorem freqSquare_self (a : H →L[ℂ] H) : star (freqSquare a)=freqSquare a := by
  simp only [freqSquare,star_add,star_mul,star_star]

theorem freqSquare_cut (hf : FreqCenterProj B f) (ha : a ∈ B) :
    freqSquare (f*a)=f*freqSquare a := by
  have h₁ := hf.commutes ha
  have h₂ := hf.commutes (show star a ∈ B from star_mem ha)
  rw [freqSquare,freqSquare,star_mul,hf.sa,mul_add]
  congr 1
  · rw [← mul_assoc,mul_assoc (star a) f,hf.sq,← h₂,mul_assoc]
  · rw [← mul_assoc,mul_assoc f a,hf.commutes (show a*star a ∈ B from mul_mem ha (star_mem ha)),
      mul_assoc,hf.sq]

theorem freqSquare_scale (t : ℝ) (a : H →L[ℂ] H) :
    freqSquare (t • a)=t^2 • freqSquare a := by
  simp only [freqSquare,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    smul_smul,sq,smul_add]

theorem freqSupported_star (hf : FreqCenterProj B f) (ha : a ∈ B) (he : f*a=a) :
    f*star a=star a := by
  rw [hf.commutes (show star a ∈ B from star_mem ha),← hf.sa,← star_mul,he]

theorem freqSupported_zero (hf : FreqCenterProj B f) (ha : a ∈ B)
    (he : f*a=a) (hu : g*b=b) (ho : f*g=0) : a*b=0 := by
  have h : a*f=a := (hf.commutes ha).symm.trans he
  calc a*b = a*f*(g*b) := by rw [hu,h]
       _ = 0 := by rw [mul_assoc,← mul_assoc f,ho,zero_mul,mul_zero]

theorem freqSquare_add (hf : FreqCenterProj B f) (hg : FreqCenterProj B g)
    (ha : a ∈ B) (hb : b ∈ B) (he : f*a=a) (hu : g*b=b) (ho : f*g=0) :
    freqSquare (a+b)=freqSquare a+freqSquare b := by
  have h₁ := freqSupported_star hf ha he
  have h₂ := freqSupported_star hg hb hu
  have h₃ := hg.mvn.orth hf.mvn ho
  simp only [freqSquare,star_add,add_mul,mul_add,
    freqSupported_zero hf (star_mem ha) h₁ hu ho,
    freqSupported_zero hf ha he h₂ ho,
    freqSupported_zero hg (star_mem hb) h₂ he h₃,
    freqSupported_zero hg hb hu h₁ h₃]
  abel

theorem freqOrth_sq (hf : FreqCenterProj B f) (ho : f*g=0)
    {u v : H} (hu : f u=u) (hv : g v=v) : ‖u+v‖^2=‖u‖^2+‖v‖^2 := by
  have he : ⟪u,v⟫_ℂ=0 := by
    calc _ = ⟪f u,g v⟫_ℂ := by rw [hu,hv]
         _ = _ := by rw [adj_pair,hf.sa,← mul_apply_eq_comp,ho,zero_apply,inner_zero_right]
  rw [norm_add_sq (𝕜 := ℂ),he,map_zero,mul_zero,add_zero]

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

theorem CentralAverage.cut (h : CentralAverage d a Y) (hx : ‖x‖=1)
    (hf : FreqCenterProj (freqB S x) f) : CentralAverage d (f*a) (f*Y) := by
  refine ⟨mul_mem hf.mem h.mem,mul_mem hf.com h.comm,?_,?_,?_⟩
  · rw [star_mul,hf.sa,h.self,hf.commutes h.mem]
  · intro t
    rw [mul_apply_eq_comp,hf.flow hx d,h.fix]
  · intro w hw
    have he : ∀ t, d.m.U t (f w)=f w := fun t => by rw [hf.flow hx d,hw]
    have ht := h.test (f w) he
    rwa [adj_pair,adj_pair,hf.sa,← mul_apply_eq_comp,← mul_apply_eq_comp] at ht

theorem CentralAverage.plus {Z : H →L[ℂ] H} (h : CentralAverage d a Y)
    (k : CentralAverage d b Z) : CentralAverage d (a+b) (Y+Z) := by
  refine ⟨add_mem h.mem k.mem,add_mem h.comm k.comm,?_,?_,?_⟩
  · rw [star_add,h.self,k.self]
  · intro t
    rw [add_apply,map_add,h.fix,k.fix]
  · intro w hw
    rw [add_apply,add_apply,inner_add_right,inner_add_right,h.test w hw,k.test w hw]

theorem CentralAverage.realScale (h : CentralAverage d a Y) (t : ℝ) :
    CentralAverage d (t • a) (t • Y) := by
  simpa only [Complex.coe_smul] using h.scale t

theorem CentralAverage.freq_test (h : CentralAverage d a Y) : PureSW.qv Y x=PureSW.qv a x :=
  congrArg RCLike.re (h.test x d.U_fixed).symm

theorem freqSquare_qv (a : H →L[ℂ] H) (x : H) :
    qv (freqSquare a) x=‖a x‖^2+‖star a x‖^2 := by
  rw [freqSquare,freq_qv_add,← freq_qv_square,← freq_qv_square (star a),star_star]

theorem CentralAverage.freq_pos (h : CentralAverage d (freqSquare a) Y)
    (hx : ‖x‖=1) (hp : FreqCenterProj (freqB S x) p)
    (ha : a ∈ freqB S x) (hpa : p*a=a) (hne : a≠0) :
    0<PureSW.qv Y (p x) := by
  have hh := (h.cut hx hp).freq_test
  rw [← freqSquare_cut hp ha,hpa,freqSquare_qv] at hh
  rw [← qv_pull,hp.sa,mul_assoc,← hp.commutes h.mem,← mul_assoc,hp.sq,hh]
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d ha hne))) (sq_nonneg _)

end PureSW
end
