import SWStart.CentralSupply

/-! Compression to an amplified central projection preserves infinite multiplicity of the representation. -/
noncomputable section
open Set
namespace PureSW
variable {R : Type*} [CStarAlgebra R]

theorem compress_mul {v x : R} (hv : star v*v = 1) (hx : Commute (v*star v) x) (y : R) :
    (star v*x*v)*(star v*y*v) = star v*(x*y)*v := by
  have he : star v*(x*(v*star v)) = star v*x := by
    rw [← hx.eq,← mul_assoc,← mul_assoc,hv,one_mul]
  calc
    _ = star v*(x*(v*star v))*(y*v) := by simp only [mul_assoc]
    _ = _ := by rw [he]; simp only [mul_assoc]

theorem compress_iso {m : ℕ} {t : Fin m → R} {v : R} (hv : star v*v = 1)
    (ht : IsoPartition t) (hc : ∀ i, Commute (v*star v) (t i)) :
    IsoPartition (fun i => star v*t i*v) := by
  have he (i : Fin m) : star (star v*t i*v) = star v*star (t i)*v := by
    rw [star_mul,star_mul,star_star,mul_assoc]
  have hs (i : Fin m) : Commute (v*star v) (star (t i)) := by
    have hh := congrArg star (hc i).eq
    simp only [star_mul,star_star] at hh
    exact hh.symm
  constructor
  · intro i
    rw [he,compress_mul hv (hs i),ht.iso,mul_one,hv]
  · intro i j hij
    rw [he,compress_mul hv (hs i),ht.orth _ _ hij,mul_zero,zero_mul]
  · have hf (i) := compress_mul hv (hc i) (star (t i))
    simp only [he,hf]
    rw [← Finset.sum_mul,← Finset.mul_sum,ht.total,mul_one,hv]

variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

theorem cut_multiplicity {π : Rep A H} {p : H →L[ℂ] H}
    {v : Copies H →L[ℂ] Copies H} (hv : star v*v = 1) (hr : v*star v = repeatOp p)
    (hc : ∀ a, Commute (v*star v) (copiesRep π a)) :
    InfiniteMultiplicity (cutRep (copiesRep π) v hv hc) := by
  let δ := diagonalEmbed H
  have hshift : ShiftModel δ := copies_shift_model (StarAlgHom.id ℂ (H →L[ℂ] H))
  intro m hm
  obtain ⟨t,ht,hc'⟩ := (model_shifts ⊤ δ hshift).1 m hm
  have hpt (i) : Commute (v*star v) (t i) := by rw [hr]; exact (hc' i p).symm
  refine ⟨_,compress_iso hv ht hpt,?_⟩
  intro i a
  have he : t i*copiesRep π a = copiesRep π a*t i := (hc' i (π a)).eq
  change (star v*t i*v)*(star v*copiesRep π a*v) =
    (star v*copiesRep π a*v)*(star v*t i*v)
  rw [compress_mul hv (hpt i),compress_mul hv (hc a),he]

end PureSW
end