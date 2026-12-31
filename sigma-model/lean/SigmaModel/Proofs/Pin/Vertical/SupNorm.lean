module

public import SigmaModel.Statements.Pin.Local
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Triangle inequality for labelwise history moments used at L4653–L4659. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel

/-- The maximum of labelwise Lᵖ norms satisfies the triangle inequality. -/
theorem pinSup_add_le {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (hp : 1 ≤ p)
    (F G : I → Ω → E) :
    pinSup μ p (fun x ω => F x ω + G x ω) ≤ pinSup μ p F + pinSup μ p G := by
  unfold pinSup
  apply Finset.sup_le
  intro x hx
  exact (eLpNorm_add_le (f := F x) (g := G x) (ENNReal.one_le_ofReal.mpr hp)).trans
    (add_le_add (Finset.le_sup (f := fun i => eLpNorm (F i) (ENNReal.ofReal p) μ) hx)
      (Finset.le_sup (f := fun i => eLpNorm (G i) (ENNReal.ofReal p) μ) hx))

end SigmaModel
