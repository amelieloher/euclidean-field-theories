module

public import KPZ.Statements.Sec05.Basic

/-!
# Lemma 5.12: free kernels

The norm `‖·‖_*` is defined in Section 5.4.

Used by: Proposition 5.13 (Step 2 of the proof: the logarithm of `p_s(X₀)/p_{S-t}(X)` on the
cylinder, first two bounds), Proposition 5.15 (Step 1 of the proof: the gradient of `𝒫_{s+r,s+τ} g`,
third bound, at `1 ≤ s + r < s + τ ≤ 2` or `l = 1`).

Pure analysis: no noise, no flow.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 5.12** (Free kernels).

"There is an absolute constant `C` such that, if `1 ≤ σ ≤ 4`, or `l = 1` and `σ ≥ 1`, then for
`x ∈ 𝕋_l`, `|∇ log p_σ(x)| ≤ C(1 + |x|)`, `|∂_σ log p_σ(x)| ≤ C(1 + |x|²)`, and if
`1 ≤ r < t ≤ r + 1`, with `t ≤ 4` unless `l = 1`, then
`∫ |∇_z q_{r,t}(dy | z)| ≤ C(1 + |z| + (t - r)^{-1/2})`."

Differences of form:
* `p_σ` is the heat kernel of `½Δ` on `𝕋_l` (`periodize l (heatKernel σ)`), `|x|` the distance
  to the origin on `𝕋_l` (`torusNorm`); `1 ≤ l < ∞` (Section 5.1).
* The total variation of the vector measure `∇_z q_{r,t}(dy | z)` is written as the integral over
  `𝕋_l` (the cell) of the length of the gradient in `z` of its density `transferDensity`.
* The conclusion also says that the derivatives exist (the kernels are `C¹`, `p_σ > 0`) and that the
  last integrand is integrable: Lean gives a derivative or an integral that does not exist the
  value 0, and the uses (Step 2 of the proof of Proposition 5.13 and Step 1 of that of
  Proposition 5.15) need the derivatives themselves. -/
def FreeKernels.Stmt : Prop :=
  ∃ C : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    let p := fun (σ : ℝ) (x : Plane) => periodize l (heatKernel σ) x
    (∀ σ : ℝ, 1 ≤ σ → (σ ≤ 4 ∨ l = 1) →
      ContDiff ℝ 1 (p σ) ∧ ∀ x : Plane,
        0 < p σ x ∧
        DifferentiableAt ℝ (fun σ' => Real.log (p σ' x)) σ ∧
        ‖fderiv ℝ (fun y => Real.log (p σ y)) x‖ ≤ C * (1 + torusNorm l x) ∧
        |deriv (fun σ' => Real.log (p σ' x)) σ| ≤ C * (1 + torusNorm l x ^ 2)) ∧
    ∀ r t : ℝ, 1 ≤ r → r < t → t ≤ r + 1 → (t ≤ 4 ∨ l = 1) →
      ContDiff ℝ 1 (fun zy : Plane × Plane => transferDensity l r t zy.1 zy.2) ∧
      ∀ z : Plane,
        let dq := fun y => ‖fderiv ℝ (fun z' => transferDensity l r t z' y) z‖
        IntegrableOn dq (cell l) ∧
        (∫ y in cell l, dq y) ≤ C * (1 + torusNorm l z + (Real.sqrt (t - r))⁻¹)

end KPZ
