import SWStart.FreqMass

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x} {s t u : ℝ}
/-- Every nonzero central subcorner contains noncommuting elements. -/
def FreqNonabelian (B : StarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop :=
  ∀ z, FreqCenterProj B z → e*z=z → z≠0 →
    ∃ a ∈ B, z*a=a ∧ ∃ b ∈ B, ¬Commute a b

theorem freq_qv_center (hz : FreqCenterProj B z) (ha : a ∈ B) :
    qv a (z x)=qv (z*a) x := by
  rw [← qv_pull,hz.sa,mul_assoc,← hz.commutes ha,← mul_assoc,hz.sq]

theorem CentralAverage.center_test (h : CentralAverage d a Y) (hx : ‖x‖=1)
    (ha : a ∈ freqB S x) (hz : FreqCenterProj (freqB S x) z) :
    qv Y (z x)=qv a (z x) := by
  rw [freq_qv_center hz h.mem,freq_qv_center hz ha]
  exact (h.cut hx hz).freq_test

theorem StandardModular.freq_nonabelian
    (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hx : ‖x‖=1) (ha : a ∈ freqB S x) (hb : b ∈ freqB S x)
    (hn : ¬Commute a b) :
    ∃ e, FreqCenterProj (freqB S x) e ∧ e≠0 ∧ FreqNonabelian (freqB S x) e := by
  let c := a*b-b*a
  have hc : c ∈ freqB S x := (freqB S x).sub_mem (mul_mem ha hb) (mul_mem hb ha)
  have hc' : c≠0 := fun h => hn (sub_eq_zero.mp h)
  have hg : star c*c ∈ freqB S x := mul_mem (star_mem hc) hc
  obtain ⟨Y,hy⟩ := d.average hx hg (by rw [star_mul,star_star])
  have hp : 0<qv Y x := by
    rw [hy.freq_test,freq_qv_square]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d hc hc'))
  obtain ⟨e,he,hes,hei,hen,⟨t,ht,he'⟩,_⟩ :=
    positive_slice (freqAux_mem hy.mem hy.comm) hy.self hp
  refine ⟨e,freq_center_of_mvn (freqB_center S x) ⟨he,hes,hei⟩,hen,?_⟩
  intro z hz hez hne
  have hm := he' (z x)
  rw [← mul_apply_eq_comp,hez,hy.center_test hx hg hz,freq_qv_square] at hm
  have hv : 0<‖c (z x)‖^2 :=
    (mul_pos ht (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d hz.mem hne)))).trans_le hm
  refine ⟨z*a,mul_mem hz.mem ha,by rw [← mul_assoc,hz.sq],b,hb,?_⟩
  intro h
  have hk : z*c=0 := by
    unfold c
    rw [mul_sub,← mul_assoc,← mul_assoc,h.eq,hz.commutes hb,mul_assoc,sub_self]
  rw [← mul_apply_eq_comp,← hz.commutes hc,hk,zero_apply,norm_zero] at hv
  norm_num at hv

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
universe w

theorem freq_corner_of_not_stable_abelian (hn : ¬StableAbelian.{w}) :
    ∃ (K : Type w) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K) (T : Set (K →L[ℂ] K)) (y : K),
      ‖y‖=1 ∧ ∃ (_ : StandardModular (StarSubalgebra.centralizer ℂ T) y)
        (e : K →L[ℂ] K),
        FreqCenterProj (freqB T y) e ∧ e≠0 ∧ FreqNonabelian (freqB T y) e := by
  by_contra h
  apply hn
  intro K _ _ _ _ T y hy
  intro R d a ha _ b hb
  by_contra hab
  obtain ⟨e,he,hne,hna⟩ := d.freq_nonabelian hy ha hb hab
  exact h ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,T,y,hy,d,e,he,hne,hna⟩

end PureSW
end
