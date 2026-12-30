import SWStart.MvNUniform

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem MvNProj.norm_apply (hp : MvNProj C p) (y : H) : ‖p y‖ ≤ ‖y‖ :=
  (p.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hp.bound)

theorem MvNProj.fix_sub (hp : MvNProj C p) (hq : MvNProj C q) (h : p*q=q) :
    p*(p-q)=p-q ∧ p-(p-q)=q := by
  rw [mul_sub,hp.sq,h,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem mvn_take (hp : MvNProj C p) (q : H →L[ℂ] H) (y : H) :
    ∃ e, MvNLe C e q ∧ p*e=e ∧
      ∀ f, MvNLe C f q → p*f=f → ‖f y‖ ≤ 2*‖e y‖ := by
  have _hp := hp.sq
  let S := {d : ℝ | ∃ e, MvNLe C e q ∧ p*e=e ∧ d=‖e y‖}
  have hz : (0:ℝ) ∈ S :=
    ⟨0,(mvn_zero (C := C)).le (mul_zero _),mul_zero _,by rw [zero_apply,norm_zero]⟩
  have hb : BddAbove S := by
    refine ⟨‖y‖,?_⟩
    rintro _ ⟨e,he,_,rfl⟩
    exact he.src.norm_apply y
  by_cases h : 0<sSup S
  · obtain ⟨d,⟨e,he,hpe,hd⟩,h'⟩ := exists_lt_of_lt_csSup
      (show S.Nonempty from ⟨0,hz⟩) (show sSup S/2<sSup S by linarith)
    refine ⟨e,he,hpe,fun f hf hp' => ?_⟩
    exact (le_csSup hb (show ‖f y‖ ∈ S from ⟨f,hf,hp',rfl⟩)).trans (by linarith)
  · refine ⟨0,(mvn_zero (C := C)).le (mul_zero _),mul_zero _,fun f hf hp' => ?_⟩
    exact (le_csSup hb (show ‖f y‖ ∈ S from ⟨f,hf,hp',rfl⟩)).trans
      ((not_lt.mp h).trans (by positivity))

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

structure MvNPeeling (C : StarSubalgebra ℂ (H →L[ℂ] H))
    (p q : H →L[ℂ] H) (y : H) (P : ℕ → H →L[ℂ] H) (r : H →L[ℂ] H) : Prop where
  initial : P 0=p
  proj : ∀ i, MvNProj C (P i)
  down : ∀ i, P i*P (i+1)=P (i+1)
  pieces : ∀ i, MvNLe C (P i-P (i+1)) q
  residual : MvNProj C r
  limit : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (r x))
  singular : ∀ a ∈ commutantAlgebra C, q (a (r y))=0

theorem mvn_peeling (hp : MvNProj C p) (hq : MvNProj C q) (y : H) :
    ∃ P r, MvNPeeling C p q y P r := by
  let A := {e | MvNProj C e}
  have next (e : A) : ∃ d : A, e.val*d.val=d.val ∧ MvNLe C (e.val-d.val) q ∧
      ∀ f, MvNLe C f q → e.val*f=f → ‖f y‖ ≤ 2*‖(e.val-d.val) y‖ := by
    obtain ⟨u,hu,he,h⟩ := mvn_take e.property q y
    obtain ⟨hw,hw'⟩ := e.property.fix_sub hu.src he
    refine ⟨⟨_,e.property.sub hu.src he⟩,hw,?_⟩
    change MvNLe C (e.val-(e.val-u)) q ∧ _
    simp only [hw']
    exact ⟨hu,h⟩
  choose F hF using next
  let G (i : ℕ) : A := Nat.rec (motive := fun _ => A) ⟨p,hp⟩ (fun _ => F) i
  let P (i : ℕ) := (G i).val
  have hP (i) : MvNProj C (P i) := (G i).property
  have hd (i) : P i*P (i+1)=P (i+1) := (hF (G i)).1
  obtain ⟨r,hr,hl,hs,_⟩ := mvn_strong_inf hP hd
  refine ⟨P,r,rfl,hP,hd,fun i => (hF (G i)).2.1,hr,hl,?_⟩
  intro a ha
  obtain ⟨e,f,v,hv,he,_,hm,hf⟩ := mvn_polar
    (show q*a*r ∈ commutantAlgebra C from mul_mem (mul_mem hq.mem ha) hr.mem)
  have hre := hm r hr (by rw [mul_assoc,hr.sq])
  have hqf := hf q (by rw [← mul_assoc,← mul_assoc,hq.sq])
  have heq : MvNLe C e q := ⟨f,v,hv,hqf⟩
  have hb (i) : ‖e y‖≤2*‖P i y-P (i+1) y‖ :=
    (hF (G i)).2.2 e heq (mvn_mul_chain (hs i) hre)
  have h0 : ‖e y‖≤0 := by
    have ht := ((hl y).sub ((hl y).comp (tendsto_add_atTop_nat 1))).norm.const_mul (2 : ℝ)
    simpa only [sub_self,norm_zero,mul_zero] using
      le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hb)
  have hz := norm_le_zero_iff.mp h0
  have hhy := DFunLike.congr_fun he y
  rw [mul_apply_eq_comp _ e,hz,map_zero] at hhy
  exact hhy.symm

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

theorem mvn_singular_approx (hq : MvNProj C q) {y x : H}
    (hy : ∀ a ∈ commutantAlgebra C, q (a y)=0) (hx : q x=x)
    (N : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ a ∈ C, ‖star a y-(N : ℂ) • y‖^2 + ‖a x‖^2 < δ := by
  let D := commutantAlgebra C
  let M : Submodule ℂ H :=
    { carrier := {u | ∃ a ∈ D, a y = u}
      zero_mem' := ⟨0,D.zero_mem,rfl⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,D.add_mem ha hb,rfl⟩
      smul_mem' := by
        rintro c _ ⟨a,ha,rfl⟩
        exact ⟨c • a,D.toSubalgebra.toSubmodule.smul_mem c ha,rfl⟩ }
  let K := M.topologicalClosure
  let _ : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let Z := K.starProjection
  have hz : MvNProj D Z := by
    apply mvn_star_projection
    intro a ha
    have hi : MapsTo a (M : Set H) M := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨a*b,mul_mem ha hb,rfl⟩
    exact hi.closure a.continuous
  have hzy : Z y=y :=
    Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure ⟨1,D.one_mem,rfl⟩)
  have hqz : q*Z=0 := by
    have h : (M : Set H) ⊆ {u | q u=0} := by
      rintro _ ⟨a,ha,rfl⟩
      exact hy a ha
    exact ContinuousLinearMap.ext fun u =>
      closure_minimal h (isClosed_eq q.continuous continuous_const) (K.starProjection_apply_mem u)
  have hzx : Z x=0 := by
    have hzq : Z*q=0 := by simpa only [star_mul,hz.sa,hq.sa,star_zero] using congrArg star hqz
    rw [← hx,← mul_apply_eq_comp,hzq,zero_apply]
  have hd : DoubleCommutes C ((N : ℂ) • Z) :=
    fun a ha => ((commutant_iff.mp hz.mem a (commutant_iff.mpr ha)).symm.smul_right _)
  obtain ⟨a,ha,h⟩ := mixed_approx hd y x hδ
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,hz.sa,smul_apply,smul_apply,hzy,hzx,
    smul_zero,sub_zero] at h
  exact ⟨a,ha,h⟩

end PureSW
end

noncomputable section
open Set TopologicalSpace Filter
open scoped InnerProductSpace Topology
namespace PureSW
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {p q r s t v w : H →L[ℂ] H}

variable {K A : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A]

abbrev MvNDuo (K H : Type*) [NormedAddCommGroup K] [NormedAddCommGroup H] :=
  WithLp 2 (K × H)

def mvnVec (x : K) (y : H) : MvNDuo K H := WithLp.toLp 2 (x,y)

def mvnOp (a : K →L[ℂ] K) (b : H →L[ℂ] H) : MvNDuo K H →L[ℂ] MvNDuo K H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K H).symm.toContinuousLinearMap.comp
    ((a.comp (WithLp.fstL 2 ℂ K H)).prod (b.comp (WithLp.sndL 2 ℂ K H)))

omit [CompleteSpace H] [CompleteSpace K] in
theorem mvnOp_apply (a : K →L[ℂ] K) (b : H →L[ℂ] H) (x : MvNDuo K H) :
    mvnOp a b x=mvnVec (a x.fst) (b x.snd) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem mvnOp_mul (a b : K →L[ℂ] K) (c d : H →L[ℂ] H) :
    mvnOp (a*b) (c*d)=mvnOp a c*mvnOp b d := rfl

theorem mvnOp_star (a : K →L[ℂ] K) (b : H →L[ℂ] H) :
    mvnOp (star a) (star b)=star (mvnOp a b) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [← adj_pair]
  change ⟪y.fst,star a x.fst⟫_ℂ + ⟪y.snd,star b x.snd⟫_ℂ =
    ⟪a y.fst,x.fst⟫_ℂ + ⟪b y.snd,x.snd⟫_ℂ
  rw [adj_pair,adj_pair b]

def mvnDualRep (σ : Rep A K) (τ : Rep A H) : Rep A (MvNDuo K H) where
  toFun a := mvnOp (σ a) (τ a)
  map_zero' := by rw [map_zero,map_zero];rfl
  map_one' := by rw [map_one,map_one];rfl
  map_add' := by intro a b;rw [map_add,map_add];rfl
  map_mul' := by intro a b;rw [map_mul,map_mul];rfl
  commutes' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      map_smul,map_smul,map_one,map_one]
    rfl
  map_star' := by intro a;rw [map_star,map_star,mvnOp_star]

abbrev MvNImage (σ : Rep A K) := (⊤ : StarSubalgebra ℂ A).map σ

theorem mvnDual_proj (σ : Rep A K) (τ : Rep A H) :
    MvNProj (MvNImage (mvnDualRep σ τ)) (mvnOp 1 0) ∧
    MvNProj (MvNImage (mvnDualRep σ τ)) (mvnOp 0 1) := by
  constructor
  · refine ⟨commutant_iff.mpr ?_,by rw [← mvnOp_star,star_one,star_zero],
      by rw [← mvnOp_mul,one_mul,zero_mul]⟩
    rintro _ ⟨a,_,rfl⟩
    change mvnOp 1 0*mvnOp (σ a) (τ a)=mvnOp (σ a) (τ a)*mvnOp 1 0
    rw [← mvnOp_mul,← mvnOp_mul,one_mul,zero_mul,mul_one,mul_zero]
  · refine ⟨commutant_iff.mpr ?_,by rw [← mvnOp_star,star_zero,star_one],
      by rw [← mvnOp_mul,zero_mul,one_mul]⟩
    rintro _ ⟨a,_,rfl⟩
    change mvnOp 0 1*mvnOp (σ a) (τ a)=mvnOp (σ a) (τ a)*mvnOp 0 1
    rw [← mvnOp_mul,← mvnOp_mul,one_mul,zero_mul,mul_one,mul_zero]

end PureSW
end
