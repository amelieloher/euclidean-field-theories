module

public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Statements.Loc.Tiles

/-!
# e.cost.higher, spatial estimate (L4774–L4783)

The expansion is over tuples of children, with repeated children allowed. The close tuples use
Hölder on the original torus and the remaining tuples use `LocTileMoment.Stmt` on side 2W.
`FormCalc.TraceRatioBounds.Stmt` supplies bounded measurable tests depending only on the exterior
neighbours; `FormCalc.CostSub.Stmt` and `Bg.CondTower.Stmt` give the child average.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- L4776. A tuple is close if two distinct entries are within 4W, including
when the two entries select the same child. All child corners lie in the translated parent. -/
def CostHigherTupleCount.Stmt : Prop :=
  ∀ (s : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R u v W : ℕ) [NeZero R], 3 ≤ R → 0 < v → v ∣ W → 2 * W ∣ u → u ∣ R →
      ∀ a : Site R R,
      let m := u / v
      let corner := fun (z : Fin m × Fin m) =>
        a + (((v * z.1.val : ℕ) : ZMod R), ((v * z.2.val : ℕ) : ZMod R))
      let close := (Finset.univ : Finset (Fin s → Fin m × Fin m)).filter fun Z =>
        ∃ i j : Fin s, i ≠ j ∧ siteMaxDist (corner (Z i)) (corner (Z j)) ≤ 4 * W
      (close.card : ℝ) ≤ C * ((W : ℝ) / u) ^ 2 * ((m : ℝ) ^ 2) ^ s

/-- L4776–L4783 in terms of two bounds for the child norm. The weight of the
close tuples is the area fraction at scale W; the tile pressure factor appears
after taking one fourth power. No observation margin on the large torus is required. -/
def CostHigherSpatialRecurrence.Stmt : Prop :=
  ∀ (n s : ℕ), 3 ≤ n → 8 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R u v W : ℕ) [NeZero R] [NeZero (2 * W)], 3 ≤ R → 2 ≤ W →
      0 < v → v ∣ W → 2 * W ∣ u → u ∣ R → 8 * s * (v + 2) ≤ W →
      ∀ β P h h' Aₛ A₄ : ℝ, 0 < β → IsPressure n β P →
      0 < h' → h' ≤ h → 0 ≤ Aₛ → 0 ≤ A₄ →
      (∀ a : Site R R, eLpNorm (FormCalc.traceRatio (n := n) β h' a v)
        (s : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal Aₛ) →
      (∀ a : Site (2 * W) (2 * W), eLpNorm (FormCalc.traceRatio (n := n) β h' a v)
        4 (torusLaw β (2 * W) (2 * W) n) ≤ ENNReal.ofReal A₄) →
      ∀ a : Site R R,
      (∫ η, FormCalc.traceRatio (n := n) β h a u η ^ s ∂torusLaw β R R n) ≤
        C * ((W : ℝ) / u) ^ 2 * Aₛ ^ s +
          (Real.exp (excess n β P (2 * W) (2 * W) / 4) * A₄) ^ s

end SigmaModel
