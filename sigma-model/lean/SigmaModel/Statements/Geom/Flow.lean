module

public import SigmaModel.Statements.Bg.Sphere.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# b.cpt.projected-flow, P2:L1541–1547, L1594–1598, L1716–1722

The formula is the one in Compact.projectedFlow. Quantify an ambient extension
with that formula on the spins, so this file needs no compact-grid definitions.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace

namespace SigmaModel

/-- The flow is everywhere defined on unit input vectors, is the identity at
time zero, has inverse at negative time, and has the printed projected velocity.
The ambient extension and its derivatives are smooth near all allowed arguments. -/
def ProjectedConstantFlow.Stmt : Prop :=
  ∀ n : ℕ, ∃ F : (ℝ × ℝ) × (Amb n × Amb n) → Amb n,
    (∀ η t : ℝ, ∀ z q : Amb n,
      let c := inner ℝ z q
      let a := η * t
      F ((η, t), (z, q)) =
        (Real.cosh a + c * Real.sinh a)⁻¹ •
          (q - c • z + (c * Real.cosh a + Real.sinh a) • z)) ∧
    ContDiffOn ℝ ∞ F {p | Real.cosh (p.1.1 * p.1.2) +
      inner ℝ p.2.1 p.2.2 * Real.sinh (p.1.1 * p.1.2) ≠ 0} ∧
    ∀ η t : ℝ, ∀ z q : Sph n,
      let f := fun t => F ((η, t), ((z : Amb n), (q : Amb n)))
      Real.exp (-|η * t|) ≤ Real.cosh (η * t) +
        inner ℝ (z : Amb n) (q : Amb n) * Real.sinh (η * t) ∧
      ‖f t‖ = 1 ∧ f 0 = (q : Amb n) ∧
      F ((η, -t), ((z : Amb n), f t)) = (q : Amb n) ∧
      HasDerivAt f (η • Bg.spinProj (f t) z) t ∧ ‖deriv f t‖ ≤ |η|

/-- P2:L1718–1720: the noise chord energy obeys the scalar logistic equation,
and for a positive initial deficit below one has the required lower bound. -/
def ProjectedFlowNoise.Stmt : Prop :=
  ∀ n : ℕ, ∀ (z : Sph n) (f : ℝ → Amb n),
    (∀ t, ‖f t‖ = 1 ∧ HasDerivAt f (Bg.spinProj (f t) z) t) →
    let s := fun t => 1 - inner ℝ (z : Amb n) (f t)
    (∀ t, HasDerivAt s (-s t * (2 - s t)) t) ∧
    (0 ≤ s 0 → s 0 < 1 → ∀ t ≥ 0, s 0 * Real.exp (-2 * t) ≤ s t ∧ s t ≤ s 0)

/-- P2:L1722: each fixed derivative order is bounded on the unit inputs and on
a bounded time interval, also on the inverse flow. -/
def ProjectedFlowDerivativeBounds.Stmt : Prop :=
  ∀ (n k : ℕ) (T : ℝ), 0 ≤ T → ∃ C : ℝ, 0 < C ∧
    ∀ F : (ℝ × ℝ) × (Amb n × Amb n) → Amb n,
      (∀ η t : ℝ, ∀ z q : Amb n,
        let c := inner ℝ z q
        let a := η * t
        F ((η, t), (z, q)) =
          (Real.cosh a + c * Real.sinh a)⁻¹ •
            (q - c • z + (c * Real.cosh a + Real.sinh a) • z)) →
      ∀ η t : ℝ, |η| ≤ 1 → |t| ≤ T → ∀ z q : Sph n,
        ‖iteratedFDeriv ℝ k F ((η, t), ((z : Amb n), (q : Amb n)))‖ ≤ C

end SigmaModel
