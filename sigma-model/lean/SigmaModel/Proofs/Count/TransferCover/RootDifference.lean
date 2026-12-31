module

public import SigmaModel.Defs.Obs.Edges
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Decaying edge coefficients and their absolute row differences (L7023–L7027).
The row reindexing adapts the proof of `SpinRough.root_abs` in
`SigmaModel/Proofs/Spin/Rough/Gram.lean`. -/

public section

namespace SigmaModel

/-- The exponential edge-coefficient distance bounds each absolute difference row
of the associated translation invariant kernels. -/
theorem EdgeCoef.distLe_row {β β' : EdgeCoef} {a t : ℝ}
    (ha : 0 ≤ a) (h : β.DistLe β' a t) (e : EdgeOf Lattice) :
    Summable (fun f => ‖edgeKer β e f - edgeKer β' e f‖) ∧
      (∑' f, ‖edgeKer β e f - edgeKer β' e f‖) ≤ t := by
  let E : EdgeOf Lattice ≃ EdgeOf Lattice :=
    Equiv.prodCongr (Equiv.subRight e.1) (Equiv.refl _)
  let f := fun z : EdgeOf Lattice => |β z.1 e.2 z.2 - β' z.1 e.2 z.2|
  have hnonneg (z : Lattice) : 0 ≤ ∑ ν, |β z e.2 ν - β' z e.2 ν| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB (S : Finset Lattice) : ∑ z ∈ S, ∑ ν, |β z e.2 ν - β' z e.2 ν| ≤ t := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (h S)
    have hsum : ∑ ν, |β z e.2 ν - β' z e.2 ν| ≤ ∑ μ, ∑ ν, |β z μ ν - β' z μ ν| :=
      Finset.single_le_sum
        (fun μ _ => Finset.sum_nonneg fun ν _ => abs_nonneg (β z μ ν - β' z μ ν))
        (Finset.mem_univ e.2)
    exact hsum.trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (mul_nonneg ha (by unfold euclNorm; positivity))))
  have hs := summable_of_sum_le hnonneg hB
  have hs' : Summable f :=
    (summable_prod_of_nonneg fun z => abs_nonneg (β z.1 e.2 z.2 - β' z.1 e.2 z.2)).mpr
      ⟨fun _ => Summable.of_finite, by simpa only [f, tsum_fintype] using hs⟩
  have he : (fun g => ‖edgeKer β e g - edgeKer β' e g‖) = f ∘ E := by
    funext g
    simp [f, E, edgeKer, Real.norm_eq_abs]
  rw [he]
  refine ⟨E.summable_iff.mpr hs', ?_⟩
  change (∑' g, f (E g)) ≤ t
  rw [E.tsum_eq f, hs'.tsum_prod]
  simpa only [f, tsum_fintype] using hs.tsum_le_of_sum_le hB

end SigmaModel
