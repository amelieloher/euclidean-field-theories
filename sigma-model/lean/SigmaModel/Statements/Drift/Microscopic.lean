module

public import SigmaModel.Defs.Drift.Expansion
public import SigmaModel.Defs.Drift.Microscopic

/-!
# u.s67.micro-density, u.s67.micro-moments, e.drift.colour, u.s67.circle,
# u.s67.green-square
L2499–2569 and L2571–2610. The spin integrands are continuous on the compact
product of spheres. Gaussian polynomial integrability comes from `Bg.Wick`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- u.s67.micro-density, L2499–2525. `d` is the number of tangent components and
`s` the side. The partition function uses the actual nearest-neighbour bonds. -/
def DriftMicroscopicDensity.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 1 ≤ d → 3 ≤ s →
    let μ := driftMicroscopicGaussian d s
    Integrable (driftMicroL₁ (d := d) (s := s)) μ ∧
    Integrable (driftMicroL₂ (d := d) (s := s)) μ ∧
    Integrable (fun z => (driftMicroL₁ z - driftMicroA d s) ^ 2) μ ∧
    ∃ c : ℝ, DriftExpansion (fun t => Real.log (partitionFn t⁻¹ s s (d + 1)))
      (d * ((s : ℝ) ^ 2 - 1) / 2) c (driftMicroA d s) (driftMicroB d s)

/-- u.s67.micro-moments, L2526–2535. `driftMicroA` and `driftMicroL₂` are
Gaussian moments of polynomials, integrable by `Bg.Wick`. -/
def DriftMicroscopicMoments.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 1 ≤ d → 3 ≤ s →
    let v := (s : ℝ) ^ 2
    let G := Bg.torusGreen (0 : Site s s)
    let F := driftGreenMeanSq s
    let r := driftEdgeVariance s
    driftMicroA d s = d * v * r ^ 2 / 4 - (d : ℝ) * (d - 1) * G / 2 ∧
    (∫ z, driftMicroL₂ z ∂driftMicroscopicGaussian d s) =
      d * (d + 2) * ((v / 4 - d / 8) * G ^ 2 - v * r * G ^ 2 + v * r ^ 2 * G / 4) -
        (d : ℝ) ^ 3 * G ^ 2 / 8 - (d : ℝ) ^ 2 * F / 4

/-- e.drift.colour, L2537–2569. `driftMicroB` has integrable terms as in
`DriftMicroscopicDensity`. The same side `s` is used in the circle subtraction. -/
def DriftColour.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 2 ≤ d → 3 ≤ s →
    let v := (s : ℝ) ^ 2
    let G := Bg.torusGreen (0 : Site s s)
    let F := driftGreenMeanSq s
    let r := driftEdgeVariance s
    let J := driftGreenEnergySq s
    driftMicroB d s - d * driftMicroB 1 s =
      (d : ℝ) * (d - 1) * (v * J / 16 - (d - 1) / 4 * G ^ 2 -
        r / 4 * G + (d - 2) / 4 * F)

/-- u.s67.circle, L2571–2576. The circle has one tangent component. The
positive-edge matrix is finite and the angle moments follow from `Bg.Wick`. -/
def DriftCircle.Stmt : Prop :=
  ∀ (s : ℕ) [NeZero s], 3 ≤ s →
    let D := Bg.siteGradient s s
    let G : Matrix (Site s s) (Site s s) ℝ := fun x y => Bg.torusGreen (y - x)
    let C := D * G * Dᵀ
    let v := (s : ℝ) ^ 2
    let r := driftEdgeVariance s
    driftMicroB 1 s =
      -v * r ^ 3 / 24 + (v - 1) * r ^ 2 / 16 + (∑ e, ∑ f, C e f ^ 4) / 48

/-- u.s67.green-square, L2578–2610. The planar comparison and its summability
are supplied by `Bg.GreenEnergyAsymptotics`. Here only the area subtraction
needed by the coefficient calculation remains. -/
def DriftCircleSubtraction.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s →
    |4 * driftMicroB 1 s - driftMicroB 1 (2 * s)| ≤ C

end SigmaModel
