module

public import SigmaModel.Statements.Bg.Gauss2.Wick
public import SigmaModel.Statements.Bg.Lattice.GreenEstimates

/-!
# u.s67.micro-density, u.s67.micro-moments, e.drift.colour, u.s67.circle
L2502–2576. The coordinate index labels Gaussian components and sites.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace SigmaModel

noncomputable section

/-- The variance of one positive edge in the mean-zero Gaussian. -/
def driftEdgeVariance (s : ℕ) : ℝ :=
  (1 - ((s : ℝ) ^ 2)⁻¹) / 2

/-- The covariance for d tangent components in the mean-direction coordinates. -/
def driftMicroscopicCov (d s : ℕ) [NeZero s] :
    Matrix (Site s s × Fin d) (Site s s × Fin d) ℝ :=
  fun x y => if x.2 = y.2 then Bg.torusGreen (y.1 - x.1) else 0

/-- Gaussian supported on mean-zero fields, with one independent copy per component. -/
def driftMicroscopicGaussian (d s : ℕ) [NeZero s] :
    Measure ((Site s s × Fin d) → ℝ) :=
  Bg.gaussianCoords 0 (driftMicroscopicCov d s)

/-- Squared Euclidean length at a site. -/
def driftRadiusSq {d s : ℕ} (z : Site s s × Fin d → ℝ) (x : Site s s) : ℝ :=
  ∑ a, z (x, a) ^ 2

/-- The order-t correction to the log density in the mean-direction chart. -/
def driftMicroL₁ {d s : ℕ} [NeZero s] (z : Site s s × Fin d → ℝ) : ℝ :=
  let R := driftRadiusSq z
  let v := (s : ℝ) ^ 2
  (1 - d / v) / 2 * (∑ x, R x) -
    (∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2) / 8

/-- The order-t² correction to the log density in the mean-direction chart. -/
def driftMicroL₂ {d s : ℕ} [NeZero s] (z : Site s s × Fin d → ℝ) : ℝ :=
  let R := driftRadiusSq z
  let v := (s : ℝ) ^ 2
  (1 / 4 - d / (8 * v)) * (∑ x, R x ^ 2) - d / (8 * v ^ 2) * (∑ x, R x) ^ 2 -
    (∑ x, ∑ i : Fin 2,
      (R x - R (x + step s s i)) ^ 2 * (R x + R (x + step s s i))) / 16

/-- The Green row's mean square. -/
def driftGreenMeanSq (s : ℕ) [NeZero s] : ℝ :=
  ((s : ℝ) ^ 2)⁻¹ * ∑ x : Site s s, Bg.torusGreen x ^ 2

/-- The counting sum of the square of the Green energy. -/
def driftGreenEnergySq (s : ℕ) [NeZero s] : ℝ :=
  ∑ x : Site s s, Bg.greenEnergy (Bg.reduceSite s s) Bg.torusGreen x ^ 2

/-- The coefficient before period subtraction, given by the first moment. -/
def driftMicroA (d s : ℕ) [NeZero s] : ℝ :=
  ∫ z, driftMicroL₁ z ∂driftMicroscopicGaussian d s

/-- The coefficient before period subtraction, given by a moment and a variance. -/
def driftMicroB (d s : ℕ) [NeZero s] : ℝ :=
  let μ := driftMicroscopicGaussian d s
  (∫ z, driftMicroL₂ z ∂μ) + (∫ z, (driftMicroL₁ z - driftMicroA d s) ^ 2 ∂μ) / 2

/-- The second Wick component of the centered first correction, L2539. -/
def driftMicroChaos₂ {d s : ℕ} [NeZero s] (z : Site s s × Fin d → ℝ) : ℝ :=
  let D := Bg.siteGradient s s
  let A := Dᵀ * D
  let G₁ := Bg.torusGreen (0 : Site s s) - driftEdgeVariance s / 2
  let v := (s : ℝ) ^ 2
  let S := driftMicroscopicCov d s
  let W := fun (x y : Site s s) (a : Fin d) =>
    Bg.wickMonomial S (![ (x, a), (y, a)] : Fin 2 → _) Finset.univ z
  (-1 / 2 : ℝ) * ∑ x : Site s s, ∑ y : Site s s,
    (G₁ * A x y + if x = y then ((d : ℝ) - 1) / v else 0) * (∑ a, W x y a)

/-- The fourth Wick component of the centered first correction, L2540. -/
def driftMicroChaos₄ {d s : ℕ} [NeZero s] (z : Site s s × Fin d → ℝ) : ℝ :=
  let D := Bg.siteGradient s s
  let A := Dᵀ * D
  let S := driftMicroscopicCov d s
  let W := fun (x y : Site s s) (a b : Fin d) =>
    Bg.wickMonomial S (![ (x, a), (x, a), (y, b), (y, b)] : Fin 4 → _) Finset.univ z
  (-1 / 8 : ℝ) * ∑ x : Site s s, ∑ y : Site s s, A x y * (∑ a, ∑ b, W x y a b)

/-- Half the variance of the fourth Wick component. -/
def driftMicroFourthVariance (d s : ℕ) [NeZero s] : ℝ :=
  (∫ z, (driftMicroChaos₄ z) ^ 2 ∂driftMicroscopicGaussian d s) / 2

end

end SigmaModel
