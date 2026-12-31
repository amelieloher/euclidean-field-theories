module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.EntropyAcross.Windows
public import SigmaModel.Proofs.Gap.Annulus.Vertex

/-!
# GapParallelProduct: comparison with a product along parallel windows (P2:L6003–6009)

All windows lie in one square and each is separated from the union of the later ones. The
`parallel` bound of the vertex law therefore applies to every window in turn, and
`GapParallelProduct.measure_forall_le_prod` adds one error `C (2+l)² exp (-c t)` per window.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- P2:L6003–6009. -/
theorem GapParallelProduct.proof : GapParallelProduct.Stmt := by
  intro X _ v C c _ _ hinc hpar m W o l t hl hlw ht hsq hsep A hA
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  have := h.isProbability_law
  have htv : ∀ i < m, jointTV v.law (W i) ((Finset.Ico (i + 1) m).biUnion W) ≤
      ENNReal.ofReal (C * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t)) := by
    intro i hi
    refine hpar _ _ (hsep i hi).1 o l t hl hlw ht
      (Finset.union_subset (hsq i hi) ?_) (hsep i hi).2
    exact Finset.biUnion_subset.mpr fun j hj => hsq j (Finset.mem_Ico.mp hj).2
  refine (GapParallelProduct.measure_forall_le_prod v.law m W _ htv A hA).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

end SigmaModel
