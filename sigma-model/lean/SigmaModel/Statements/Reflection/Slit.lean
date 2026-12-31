module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# l.count.slope/slit (L7157–L7161, L7193–L7213)

The three-lines theorem gives the two-constants inequality via the sine strip map.
The fixed parameters of the spin model enter through the preceding continuation,
which uses complex powers at times above two (the corrected statement).
-/

@[expose] public section

namespace SigmaModel

/-- L7193–L7207. On the right half-plane the continuation is bounded by `M`.
On the real slit `(ε, ε + a]` it is bounded by `m`.
The weight in the estimate is the harmonic measure in the paper. -/
def CountSlitEstimate.Stmt : Prop :=
  ∀ (ε a M m ω : ℝ) (f : ℂ → ℂ), 0 < a → 0 < M → 0 < m → 0 < ω → ω < 1 →
    DifferentiableOn ℂ f {z | ε < z.re} →
    (∀ z : ℂ, ε < z.re → ‖f z‖ ≤ M) →
    (∀ x : ℝ, ε < x → x ≤ ε + a → ‖f (x : ℂ)‖ ≤ m) →
    ‖f ((ε + a / Real.sin (Real.pi * ω / 2) : ℝ) : ℂ)‖ ≤
      M ^ (1 - ω) * m ^ ω

/-- L7199–L7211. The three scalar arguments are `u(k/4)`, `u(7k)` and `u(25k)`.
The continuation supplies normalized half-plane and slit bounds and a lower
bound at `24/7` with arbitrary error per transverse length `Y`. This accepts
finite-temperature continuations at fixed `k,m` followed by large `m`, as well
as locally uniform holomorphic limits. The contraction is common to all limits. -/
def CountSlitContraction.Stmt : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ uQuarter uSeven uTwentyFive : ℝ, uSeven ≤ uQuarter →
      (∀ η : ℝ, 0 < η → ∃ (Y : ℝ) (f : ℂ → ℂ), 0 < Y ∧
        DifferentiableOn ℂ f {z | (1 : ℝ) / 28 < z.re} ∧
        (∀ z : ℂ, (1 : ℝ) / 28 < z.re → ‖f z‖ ≤ Real.exp (Y * (uQuarter + η))) ∧
        (∀ x : ℝ, 1 / 28 < x → x ≤ 1 / 2 →
          ‖f (x : ℂ)‖ ≤ Real.exp (Y * (uSeven / 2 + η))) ∧
        Real.exp (Y * (24 / 25 * uTwentyFive - η)) ≤ ‖f ((24 : ℂ) / 7)‖) →
      uTwentyFive ≤ ρ * uQuarter

end SigmaModel
