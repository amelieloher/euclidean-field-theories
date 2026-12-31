module

public import SigmaModel.Proofs.Exp.WeightFactor.ProductSeries

/-! # Finite readouts of absolutely convergent series (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

/-- Group an absolutely summable coefficient sequence by a finite list of readouts. -/
theorem finite_series_readout {I J : Type*} [DecidableEq J]
    (S : Finset J) (a : I → ℝ) (key : I → Option J) (f : J → ℝ)
    (ha : Summable fun i => |a i|) (hkey : ∀ i j, key i = some j → j ∈ S) :
    (∑' i, a i * (key i).elim 0 f) =
      ∑ j ∈ S, (∑' i, if key i = some j then a i else 0) * f j := by
  classical
  let c (j : J) (i : I) := if key i = some j then a i else 0
  have hc (j : J) : Summable (c j) := by
    refine ha.of_norm_bounded (fun i => ?_)
    dsimp [c]
    split <;> simp [abs_nonneg]
  have he (i : I) : a i * (key i).elim 0 f = ∑ j ∈ S, c j i * f j := by
    cases h : key i with
    | none => simp [c,h]
    | some j => simp [c,h,hkey i j h]
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun j _ => (hc j).mul_right (f j))]
  simp only [tsum_mul_right,c]

end SigmaModel.WeightFactor
