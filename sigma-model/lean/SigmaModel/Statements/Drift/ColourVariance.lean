module

public import SigmaModel.Defs.Drift.Microscopic

/-!
# e.drift.colour, L2537–2563

The Gaussian is the common mean-zero Green law. Wick labels are occurrences,
so a repeated site never removes any crossing of the two quartic factors.
Measurability and integrability come from the finite polynomial Wick formulas.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- e.drift.colour, L2537–2542. The centered first correction is the sum
of the second and fourth Wick components, which are orthogonal. -/
def DriftWickDecomposition.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 1 ≤ d → 3 ≤ s →
    let μ := driftMicroscopicGaussian d s
    (∀ z : Site s s × Fin d → ℝ,
      driftMicroL₁ z - driftMicroA d s = driftMicroChaos₂ z + driftMicroChaos₄ z) ∧
    Integrable (fun z => (driftMicroChaos₂ z) ^ 2) μ ∧
    Integrable (fun z => (driftMicroChaos₄ z) ^ 2) μ ∧
    Integrable (fun z => driftMicroChaos₂ z * driftMicroChaos₄ z) μ ∧
    (∫ z, driftMicroChaos₂ z * driftMicroChaos₄ z ∂μ) = 0

/-- e.drift.colour, L2542–2545. The trace reduction uses
`Bg.TorusGreen` and Wick pairings of two quadratic factors. -/
def DriftQuadraticVariance.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 1 ≤ d → 3 ≤ s →
    let G := Bg.torusGreen (0 : Site s s)
    let G₁ := G - driftEdgeVariance s / 2
    let v := (s : ℝ) ^ 2
    let F := driftGreenMeanSq s
    (∫ z, (driftMicroChaos₂ z) ^ 2 ∂driftMicroscopicGaussian d s) / 2 =
      (d : ℝ) / 4 * ((v - 1) * G₁ ^ 2 + 2 * G₁ * ((d : ℝ) - 1) * G + ((d : ℝ) - 1) ^ 2 * F)

/-- e.drift.colour, L2548–2563. The sixteen pairings with one component
index drop out of the circle subtraction. The eight remaining pairings
give the Green energy square via `Bg.TorusGreenSquares`. -/
def DriftQuarticColour.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 2 ≤ d → 3 ≤ s →
    let G := Bg.torusGreen (0 : Site s s)
    let r := driftEdgeVariance s
    let v := (s : ℝ) ^ 2
    driftMicroFourthVariance d s - d * driftMicroFourthVariance 1 s =
      (d : ℝ) * (d - 1) / 4 *
        ((v - 1) * G ^ 2 - v * r ^ 2 * G + v * driftGreenEnergySq s / 4)

end SigmaModel
