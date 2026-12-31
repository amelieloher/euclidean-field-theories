module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The mollifier `η`, its autocorrelation `ρ` and the pair potential `w`

Section 2: "Let `η` be a smooth, radial, nonnegative function on `ℝ²` with integral one,
supported in `B_{1/8}`."
Section 2: "`ρ = η * η̌`, `w = vρ_d`."
The periodised potential `w^l` of Section 8.1 is `periodize l (pairPotential η d v)`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution

namespace KPZ

/-- A mollifier: a smooth, radial, nonnegative function on `ℝ²` with integral one, supported in
the closed disk `B_{1/8}`.

Section 2: "Let `η` be a smooth, radial, nonnegative function on `ℝ²` with integral one,
supported in `B_{1/8}`." "Supported in" is read as `support η ⊆ closedBall 0 (1/8)`; since `η` is
continuous this is the same as `tsupport η ⊆ closedBall 0 (1/8)`, and `η` then vanishes on the
circle of radius `1/8`.

This is weaker than `tsupport η ⊆ ball 0 (1/8)` (compact support inside the open disk). Every
theorem quantifies over all mollifiers, so a weaker condition on `η` makes the theorems
stronger. -/
structure Mollifier where
  /-- The function `η`. -/
  toFun : Plane → ℝ
  /-- `η` is smooth (`C^∞`). -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- `η` is radial. -/
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → toFun x = toFun y
  /-- `η ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- `∫ η = 1`. -/
  integral_eq_one : ∫ x, toFun x = 1
  /-- `η` vanishes outside `B_{1/8}`. -/
  support_subset : Function.support toFun ⊆ Metric.closedBall 0 (1 / 8)

namespace Mollifier

instance : CoeFun Mollifier fun _ => Plane → ℝ := ⟨Mollifier.toFun⟩

/-- The autocorrelation `ρ = η * η̌` of the mollifier, `ρ(x) = ∫ η(t) η(t - x) dt`.

Section 2: "`ρ = η * η̌`", with `η̌(x) = η(-x)` (Section 2). This is Mathlib's
convolution `η ⋆ η̌` for the Lebesgue measure on `ℝ²`. -/
def autocorr (η : Mollifier) : Plane → ℝ := (η : Plane → ℝ) ⋆ fun x => η (-x)

end Mollifier

/-- The pair potential `w = v ρ_d` on the plane (not periodised).

Section 2: "`w = vρ_d`", the spatial covariance of the noise `dW` in (2.2)
(Section 2). Its periodisation `w^l` is `periodize l (pairPotential η d v)`
(Section 8.1). -/
def pairPotential (η : Mollifier) (d v : ℝ) (x : Plane) : ℝ := v * rescale d η.autocorr x

end KPZ
