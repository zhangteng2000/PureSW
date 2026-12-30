import SWStart.FreqSupport

noncomputable section
open Set TopologicalSpace Filter Metric
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} {S : Set (H →L[ℂ] H)}
  {x : H} {a b e f g p q z Y : H →L[ℂ] H} {r L δ : ℝ}
def FreqPiece (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (f : H →L[ℂ] H) (r L δ : ℝ) : Prop :=
  ∃ a ∈ freqB S x, f*a=a ∧ ‖star a x‖^2 ≤ L*‖a x‖^2 ∧
    ‖radFreq d.j r x a‖^2 ≤ δ*‖a x‖^2 ∧
    ∃ Y, CentralAverage d (freqSquare a) Y ∧
      ∀ w, ‖f w‖^2≤qv Y w ∧ qv Y w≤2*‖f w‖^2

variable {d : StandardModular (StarSubalgebra.centralizer ℂ S) x}

theorem freqPiece_zero (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (r L δ : ℝ) : FreqPiece d 0 r L δ := by
  have h : CentralAverage d 0 0 :=
    ⟨zero_mem _,zero_mem _,star_zero _,fun t => map_zero _,fun _ _ => rfl⟩
  refine ⟨0,zero_mem _,zero_mul _,?_,?_,0,?_,?_⟩
  · simp
  · simp [radFreq]
  · simpa only [freqSquare,star_zero,zero_mul,zero_add] using h
  · intro w
    simp [freq_qv_zero]

theorem freq_smul_limit {u v : H} {c : ℝ} (t : ℝ) (h : ‖u‖^2≤c*‖v‖^2) :
    ‖t • u‖^2≤c*‖t • v‖^2 := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem freq_piece_of_slice (hx : ‖x‖=1) (hf : FreqCenterProj (freqB S x) f)
    (ha : a ∈ freqB S x) (hy : CentralAverage d (freqSquare a) Y)
    (h₁ : ‖star (f*a) x‖^2 ≤ L*‖(f*a) x‖^2)
    (h₂ : ‖radFreq d.j r x (f*a)‖^2 ≤ δ*‖(f*a) x‖^2)
    {c : ℝ} (hc : 0<c)
    (hk : ∀ w, c*‖f w‖^2 ≤ qv Y (f w) ∧ qv Y (f w) ≤ 2*c*‖f w‖^2) :
    FreqPiece d f r L δ := by
  let t := Real.sqrt c⁻¹
  have ht : t^2=c⁻¹ := Real.sq_sqrt (by positivity)
  have hm : t • (f*a) ∈ freqB S x := by
    rw [← Complex.coe_smul]
    exact (freqB S x).smul_mem (mul_mem hf.mem ha) _
  refine ⟨_,hm,?_,?_,?_,t^2 • (f*Y),?_,?_⟩
  · rw [mul_smul_comm,← mul_assoc,hf.sq]
  · rw [star_smul,star_trivial,smul_apply,smul_apply]
    exact freq_smul_limit t h₁
  · rw [radFreq_scale,smul_apply]
    exact freq_smul_limit t h₂
  · rw [freqSquare_scale,freqSquare_cut hf ha]
    exact (hy.cut hx hf).realScale _
  · intro w
    have he : qv (f*Y) w=qv Y (f w) := by
      rw [← qv_pull,hf.sa,mul_assoc,← hf.commutes hy.mem,← mul_assoc,hf.sq]
    rw [qv_smul,he,ht,le_inv_mul_iff₀ hc,inv_mul_le_iff₀ hc]
    exact ⟨(hk w).1,(hk w).2.trans_eq (by ring)⟩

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

theorem FreqSeeds.piece (h : FreqSeeds (freqB S x) d.j x e r L)
    (hx : ‖x‖=1) (hp : FreqCenterProj (freqB S x) p) (hep : e*p=p)
    (hne : p≠0) (hδ : 0<δ) :
    ∃ f, FreqCenterProj (freqB S x) f ∧ p*f=f ∧ f≠0 ∧ FreqPiece d f r L δ := by
  obtain ⟨a,ha,hpa,hn,hk⟩ := h _ hp hep hne δ hδ
  obtain ⟨Y,hy⟩ := d.average hx (freqSquare_mem ha) (freqSquare_self a)
  obtain ⟨f,hf,hpf,hfn,c,hc,hb⟩ := freq_slice (freqB_center S x) hp hy.mem hy.comm
    hy.self (hy.freq_pos hx hp ha hpa hn)
  exact ⟨f,hf,hpf,hfn,freq_piece_of_slice hx hf ha hy (hk _ hf).1 (hk _ hf).2 hc hb⟩

theorem FreqPiece.add (h : FreqPiece d f r L δ) (k : FreqPiece d g r L δ)
    (hx : ‖x‖=1) (hf : FreqCenterProj (freqB S x) f)
    (hg : FreqCenterProj (freqB S x) g) (ho : f*g=0) :
    FreqPiece d (f+g) r L δ := by
  obtain ⟨a,ha,he,h₁,h₂,Y,hY,hY'⟩ := h
  obtain ⟨b,hb,hu,k₁,k₂,Z,hZ,hZ'⟩ := k
  have hz : f*b=0 := by
    calc f*b = f*(g*b) := by rw [hu]
         _ = _ := by rw [← mul_assoc,ho,zero_mul]
  have hz' : g*a=0 := by
    calc g*a = g*(f*a) := by rw [he]
         _ = _ := by rw [← mul_assoc,hg.mvn.orth hf.mvn ho,zero_mul]
  have hv : ‖(a+b) x‖^2=‖a x‖^2+‖b x‖^2 := by
    rw [add_apply]
    exact freqOrth_sq hf ho (DFunLike.congr_fun he x) (DFunLike.congr_fun hu x)
  refine ⟨a+b,add_mem ha hb,?_,?_,?_,Y+Z,?_,?_⟩
  · rw [add_mul,mul_add,mul_add,he,hu,hz,hz',zero_add,add_zero]
  · have hf' : f (star a x)=star a x := DFunLike.congr_fun (freqSupported_star hf ha he) x
    have hg' : g (star b x)=star b x := DFunLike.congr_fun (freqSupported_star hg hb hu) x
    rw [hv,star_add,add_apply,freqOrth_sq hf ho hf' hg',mul_add]
    exact add_le_add h₁ k₁
  · have hf' : f (radFreq d.j r x a)=radFreq d.j r x a := by rw [hf.project hx d ha,he]
    have hg' : g (radFreq d.j r x b)=radFreq d.j r x b := by rw [hg.project hx d hb,hu]
    have hh : radFreq d.j r x (a+b)=radFreq d.j r x a+radFreq d.j r x b := by
      simp only [radFreq,star_add,add_apply,map_add,smul_add]
      abel
    rw [hv,hh,freqOrth_sq hf ho hf' hg',mul_add]
    exact add_le_add h₂ k₂
  · rw [freqSquare_add hf hg ha hb he hu ho]
    exact hY.plus hZ
  · intro w
    have hh : ‖f w+g w‖^2=‖f w‖^2+‖g w‖^2 :=
      freqOrth_sq hf ho (DFunLike.congr_fun hf.sq w) (DFunLike.congr_fun hg.sq w)
    rw [add_apply,hh,freq_qv_add,mul_add]
    exact ⟨add_le_add (hY' w).1 (hZ' w).1,add_le_add (hY' w).2 (hZ' w).2⟩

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

def FreqPart (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (p : H →L[ℂ] H) (r L δ : ℝ) :=
  FreqCenterProj (freqB S x) p ∧ FreqPiece d p r L δ

theorem freqPart_zero (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (r L δ : ℝ) : FreqPart d 0 r L δ := ⟨freq_zero _,freqPiece_zero d r L δ⟩

theorem freq_take (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (p : H →L[ℂ] H) (r L δ : ℝ) :
    ∃ f, FreqPart d f r L δ ∧ p*f=f ∧
      ∀ g, FreqPart d g r L δ → p*g=g → ‖g x‖≤2*‖f x‖ := by
  let E := {t : ℝ | ∃ f, FreqPart d f r L δ ∧ p*f=f ∧ t=‖f x‖}
  have hz : (0:ℝ) ∈ E :=
    ⟨0,freqPart_zero d r L δ,mul_zero _,by rw [zero_apply,norm_zero]⟩
  have hb : BddAbove E := by
    refine ⟨‖x‖,?_⟩
    rintro _ ⟨f,hf,_,rfl⟩
    exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf.1.mvn.bound)
  by_cases h : 0<sSup E
  · obtain ⟨t,⟨f,hf,hp,ht⟩,h'⟩ := exists_lt_of_lt_csSup
      (show E.Nonempty from ⟨0,hz⟩) (show sSup E/2<sSup E by linarith)
    refine ⟨f,hf,hp,fun g hg hpg => ?_⟩
    exact (le_csSup hb (show ‖g x‖ ∈ E from ⟨g,hg,hpg,rfl⟩)).trans (by linarith)
  · refine ⟨0,freqPart_zero d r L δ,mul_zero _,fun g hg hpg => ?_⟩
    exact (le_csSup hb (show ‖g x‖ ∈ E from ⟨g,hg,hpg,rfl⟩)).trans
      ((not_lt.mp h).trans (by positivity))

theorem freq_decompose (d : StandardModular (StarSubalgebra.centralizer ℂ S) x)
    (hz : FreqCenterProj (freqB S x) z) (r L δ : ℝ) :
    ∃ P : ℕ → H →L[ℂ] H, P 0=z ∧ (∀ i, FreqCenterProj (freqB S x) (P i)) ∧
      (∀ i, P i*P (i+1)=P (i+1)) ∧ (∀ i, FreqPart d (P i-P (i+1)) r L δ) ∧
      ∀ i g, FreqPart d g r L δ → P i*g=g → ‖g x‖≤2*‖(P i-P (i+1)) x‖ := by
  let A := {p | FreqCenterProj (freqB S x) p}
  have step (p : A) : ∃ q : A, p.val*q.val=q.val ∧
      FreqPart d (p.val-q.val) r L δ ∧
      ∀ g, FreqPart d g r L δ → p.val*g=g → ‖g x‖≤2*‖(p.val-q.val) x‖ := by
    obtain ⟨f,hf,hp,h⟩ := freq_take d p.val r L δ
    have ht : FreqCenterProj (freqB S x) p.val := p.property
    refine ⟨⟨_,ht.sub hf.1 hp⟩,?_,?_⟩
    · change p.val*(p.val-f)=p.val-f
      rw [mul_sub,ht.sq,hp]
    · change FreqPart d (p.val-(p.val-f)) r L δ ∧ _
      simp only [sub_sub_cancel]
      exact ⟨hf,h⟩
  choose F hF using step
  let G : ℕ → A := Nat.rec (motive := fun _ => A) ⟨z,hz⟩ (fun _ => F)
  exact ⟨fun i => (G i).val,rfl,fun i => (G i).property,
    fun i => (hF (G i)).1,fun i => (hF (G i)).2.1,fun i => (hF (G i)).2.2⟩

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

theorem freq_prefix (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z)
    {P : ℕ → H →L[ℂ] H} (h₀ : P 0=z)
    (hP : ∀ i, FreqCenterProj (freqB S x) (P i))
    (hd : ∀ i, P i*P (i+1)=P (i+1))
    (hm : ∀ i, FreqPart d (P i-P (i+1)) r L δ) :
    ∀ i, FreqPiece d (z-P i) r L δ := by
  have hs (i) : z*P i=P i := by
    rw [← h₀]
    exact mvn_descend (fun i => (hP i).mvn) hd (Nat.zero_le i)
  intro i
  induction i with
  | zero => rw [h₀,sub_self];exact freqPiece_zero _ _ _ _
  | succ i ih =>
    have ho : (z-P i)*(P i-P (i+1))=0 := by
      rw [sub_mul,mul_sub,mul_sub,hs,hs,(hP i).sq,hd,sub_self]
    have ht := ih.add (hm i).2 hx (hz.sub (hP i) (hs i)) (hm i).1 ho
    rwa [sub_add_sub_cancel] at ht

theorem FreqSeeds.cover (h : FreqSeeds (freqB S x) d.j x e r L)
    (hx : ‖x‖=1) (hz : FreqCenterProj (freqB S x) z) (hez : e*z=z)
    (hne : z≠0) (hδ : 0<δ) :
    ∃ f, FreqCenterProj (freqB S x) f ∧ z*f=f ∧ ‖z x‖^2/2≤‖f x‖^2 ∧
      FreqPiece d f r L δ := by
  obtain ⟨P,h₀,hP,hd,hm,hb⟩ := freq_decompose d hz r L δ
  obtain ⟨p,hp,hl,hs,_⟩ := mvn_strong_inf (fun i => (hP i).mvn) hd
  have hzp : z*p=p := h₀ ▸ hs 0
  have hp₀ : p=0 := by
    by_contra hp'
    obtain ⟨g,hg,hpg,hne',hkg⟩ := h.piece hx (freq_center_of_mvn (freqB_center S x) hp)
      (mvn_mul_chain hez hzp) hp' hδ
    have hbound (i) : ‖g x‖≤2*‖P i x-P (i+1) x‖ := hb i g ⟨hg,hkg⟩ (mvn_mul_chain (hs i) hpg)
    have hlim := ((hl x).sub ((hl x).comp (tendsto_add_atTop_nat 1))).norm.const_mul (2 : ℝ)
    have h₁ : ‖g x‖ ≤ 0 := by
      simpa only [sub_self,norm_zero,mul_zero] using
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound)
    exact freq_sep d hg.mem hne' (norm_le_zero_iff.mp h₁)
  have hl' : Tendsto (fun i => ‖P i x‖^2) atTop (𝓝 0) := by
    simpa only [hp₀,zero_apply,norm_zero,zero_pow (show (2:ℕ)≠0 by decide)] using
      (hl x).norm.pow 2
  have hpos : 0<‖z x‖^2/2 :=
    half_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (freq_sep d hz.mem hne)))
  obtain ⟨i,hi⟩ := (hl'.eventually (gt_mem_nhds hpos)).exists
  have hzi : z*P i=P i := by
    rw [← h₀]
    exact mvn_descend (fun i => (hP i).mvn) hd (Nat.zero_le i)
  refine ⟨_,hz.sub (hP i) hzi,by rw [mul_sub,hz.sq,hzi],?_,
    freq_prefix hx hz h₀ hP hd hm i⟩
  rw [sub_apply,mvn_norm_diff hz.mvn (hP i).mvn hzi]
  change ‖P i x‖^2 < ‖z x‖^2/2 at hi
  linarith

end PureSW
end
