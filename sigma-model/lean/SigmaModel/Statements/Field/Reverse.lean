module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Lp.LyonsZheng
public import SigmaModel.Statements.Bg.Lp.OneStep
public import SigmaModel.Statements.Bg.Process.Torus

/-!
# e.field.reverse (L8085–L8091)

The scaled carré du champ uses the microscopic gradient of `LocalFun`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- e.field.reverse (L8087–L8091, used at L8114, L8137 and L8181–L8184).
Use `Bg.LyonsZheng.ReversalBound`, `Bg.OneStep.MomentBound` and the semigroup law of
`IsLangevin`. The input for the reversal is `Bg.LangevinReversal.Stmt`: a finite window
read backwards has the same finite-dimensional laws, so the bounds and the orthogonality of the
forward increments hold for the backward ones. A stationary finite window may be shifted to
nonnegative time.
All functions in the norms are measurable and bounded by smoothness and compactness,
and the evaluations are measurable by `IsLangevin.measurable`.
Vector tests use the trace, the sum of the component energies.
The constant depends on the half-moment order and the fixed target dimension
(the applications use the spin dimension or scalar tests). Bound each component
energy by the trace and use Minkowski. -/
def FieldReverse.Stmt : Prop :=
  ∀ n k m : ℕ, 3 ≤ n → 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ β r : ℝ, 0 < β → 0 < r →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (G : Fin k → LocalFun (Site R R) n),
    ∀ (t d : ℝ≥0),
      let τ := (r ^ 2 / β).toNNReal
      eLpNorm (fun o => (WithLp.toLp 2 fun i =>
        (G i).val (q ((t + d) * τ) o) - (G i).val (q (t * τ) o) :
          EuclideanSpace ℂ (Fin k))) (2 * m : ℝ≥0∞) P ≤
        ENNReal.ofReal (C * Real.sqrt d) *
          (eLpNorm (fun η => (τ : ℝ) *
              ∑ i, ∑ x : Site R R, ‖(G i).grad η x‖ ^ 2)
            (m : ℝ≥0∞) (torusLaw β R R n)) ^ (1 / 2 : ℝ)

end SigmaModel
