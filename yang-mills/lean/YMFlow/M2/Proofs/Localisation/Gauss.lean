module

public import YMFlow.M2.Proofs.Localisation.PartII
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Series.Series02

/-!
# l.localisation, part (iii), first claim: `Tail` (10:89, proof 10:102)

Chernoff bounds for the coordinates of `Z` (laws from M1 `IsCentredGaussianField` with one link), the
union bound over the links and the coordinates, and the sum of `exp(-ρ|e - f|)` over the links (counted
in boxes). The measurability of the coordinate vector is copied from M1 `Proofs/GaussCompare/Real.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Gaussian tails -/

/-! ## The coordinates of a Gaussian field -/

/-! ## The sum over the links of `exp(-ρ|e - f|)` -/

/-! ## `Tail` -/

/-- `ρ = 1/(2κ²)`. -/
def ρN (N : ℕ) : ℝ := 1 / (2 * Lib.Misc.nn N ^ 2)

theorem κN_eq (N : ℕ) : Lib.Misc.nn N = (Fintype.card (LieIdx N) : ℝ) + 1 := by rw [Lib.Misc.nn]

theorem ρN_eq (N : ℕ) : ρN N = 1 / (2 * Lib.Misc.nn N ^ 2) := by rw [ρN]

theorem ρN_pos (N : ℕ) : 0 < ρN N := by have := Lib.Gaussian.κN_pos N; unfold ρN; positivity

/-- The constant of `Tail`. -/
def CT (N : ℕ) (w : ℝ) : ℝ :=
  max (Real.exp (2 * w))
    (2 * Fintype.card (LieIdx N) * Lib.Series.Sρ (ρN N) * Real.exp (w ^ 2 / (4 * ρN N)))

theorem exp_le_CT (N : ℕ) (w : ℝ) : Real.exp (2 * w) ≤ CT N w := le_max_left _ _

theorem le_CT (N : ℕ) (w : ℝ) :
    2 * Fintype.card (LieIdx N) * Lib.Series.Sρ (ρN N) * Real.exp (w ^ 2 / (4 * ρN N)) ≤ CT N w :=
  le_max_right _ _

end YMFlow.M2.Proofs.Localisation
