module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# b.laplace-two

`l.drift.finite` fixes one output spin for a positive Hessian and supplies the local
chart expansion and Gaussian tails (L2214–L2236). `u.s67.scales` uses the joint
integral after the same pinning (L2472–L2490). `u.s67.micro-density` uses the compact
alignment cutoff and Gaussian on mean-zero fields (L2499–L2525); `u.s67.circle` uses
pinned Euclidean angles and cosine Taylor bounds (L2571–L2576). These chart actions
and cutoffs are measurable. Coercivity and Gaussian polynomial moments supply the
dominating integrals; a nonzero reference measure gives the positive leading integral.
See `S67.Laplace.expansion` and, for the logarithm
step from `s67/Expansion.lean`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Asymptotics Topology

namespace SigmaModel.Bg

/-- `c` is the Gaussian decay rate, `r` the inner chart radius, `t₀` the parameter
range, and `C,k` the polynomial growth bounds. The implicit remainder constant may
depend on the input data. The Gaussian moment of order `3 * k + 6` suffices. -/
def LaplaceTwo.Stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N H X₁ X₂ : Ω → ℝ) (χ Φ ρ : ℝ → Ω → ℝ) (c r t₀ C : ℝ) (k : ℕ),
    0 < c → 0 < r → 0 < t₀ → 0 ≤ C →
    (∀ u, 0 ≤ N u) →
    Integrable (fun u => (1 + N u) ^ (3 * k + 6) * Real.exp (-(c * N u ^ 2))) μ →
    (∀ u, c * N u ^ 2 ≤ H u) →
    AEStronglyMeasurable H μ → AEStronglyMeasurable X₁ μ → AEStronglyMeasurable X₂ μ →
    (∀ u, |X₁ u| ≤ C * (1 + N u) ^ k ∧ |X₂ u| ≤ C * (1 + N u) ^ k) →
    (∀ t, 0 < t → t < t₀ → AEStronglyMeasurable (fun u => χ t u * Real.exp (Φ t u)) μ) →
    (∀ t u, 0 < t → t < t₀ →
      0 ≤ χ t u ∧ χ t u ≤ 1 ∧ (t * N u ^ 2 ≤ r ^ 2 → χ t u = 1)) →
    (∀ t u, 0 < t → t < t₀ → χ t u ≠ 0 →
      Φ t u = -H u + t * X₁ u + t ^ 2 * X₂ u + t ^ 3 * ρ t u ∧
      |ρ t u| ≤ C * (1 + N u) ^ k ∧ Φ t u ≤ -(c * N u ^ 2)) →
    let h₀ := fun u => Real.exp (-H u)
    let h₁ := fun u => X₁ u * h₀ u
    let h₂ := fun u => (X₂ u + X₁ u ^ 2 / 2) * h₀ u
    let f := fun t => ∫ u, χ t u * Real.exp (Φ t u) ∂μ
    Integrable h₀ μ ∧ Integrable h₁ μ ∧ Integrable h₂ μ ∧
    Integrable (fun u => X₂ u * h₀ u) μ ∧
    Integrable (fun u => X₁ u ^ 2 * h₀ u) μ ∧
    (μ ≠ 0 → 0 < ∫ u, h₀ u ∂μ) ∧
    (∀ t, 0 < t → t < t₀ → Integrable (fun u => χ t u * Real.exp (Φ t u)) μ) ∧
    (fun t => f t - ((∫ u, h₀ u ∂μ) + t * (∫ u, h₁ u ∂μ) + t ^ 2 * (∫ u, h₂ u ∂μ)))
      =O[𝓝[>] 0] (fun t => t ^ 3)

/-- The logarithm step with raw integral coefficients `z,a,b` from L2522–L2525.
The remainder constant depends on `z,a,b` and the input error bound. -/
def LaplaceLog.Stmt : Prop :=
  ∀ (f : ℝ → ℝ) (z a b : ℝ), 0 < z →
    (fun t => f t - (z + t * a + t ^ 2 * b)) =O[𝓝[>] 0] (fun t => t ^ 3) →
    (∀ᶠ t in 𝓝[>] 0, 0 < f t) ∧
    (fun t => Real.log (f t) -
      (Real.log z + t * (a / z) + t ^ 2 * (b / z - (a / z) ^ 2 / 2)))
      =O[𝓝[>] 0] (fun t => t ^ 3)

end SigmaModel.Bg
