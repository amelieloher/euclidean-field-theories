module

public import SigmaModel.Defs.Stable.TwoField
public import SigmaModel.Statements.Stable.Limit

/-!
# Two-field restrictions and bounds for mixed derivatives

Node u.s1415.typreal, L6519–L6546. The restricted integral uses the same bounded
continuous spin sources and finite probability law as the full transform.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace SigmaModel

/-- u.s1415.typreal, L6514–L6519. Use the stable approximants from
`RotorPolynomialStability.Stmt`, their limit from `RotorTransformLimit.Stmt`, and
`RotorTransformNormalization.Stmt`. `Bg.HurwitzTube.Stmt` takes unused fields to
zero. The pointwise bound on the compact configuration space gives the uniform
bound on the bidisc and the integrability of the exponential. -/
def RotorRestrictedFields : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (d : ℕ), 2 ≤ d →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V), g.Ferromagnetic →
    ∀ (A B : Finset V), Disjoint A B → A.card ≤ m → B.card ≤ m →
    ∀ v, RotorDirections (A ∪ B) (d := d) v →
    let f := g.twoField A B v
    RotorBiApprox f ∧ Differentiable ℂ (fun zw : ℂ × ℂ => f zw.1 zw.2) ∧
    ∀ z w : ℂ, ‖z‖ ≤ rotorComparisonRadius m → ‖w‖ ≤ rotorComparisonRadius m →
      ‖f z w - 1‖ < 1

/-- u.s1415.typreal, L6519. Restriction of the graph theorem to the two sources. -/
def RotorRestrictFields.Stmt : Prop :=
  RotorPolynomialStability.Stmt → RotorTransformLimit.Stmt → RotorTransformNormalization.Stmt →
  RotorRestrictedFields

/-- u.s1415.typreal, L6521–L6530. Specialize one field at a real value using
`Bg.Hurwitz.Stmt`. The sign of `Bg.LogDerivativeRoots.Stmt` and the one-variable
pole argument give the bounds in either variable. There are no integrals. -/
def RotorLogOneSide.Stmt : Prop :=
  ∀ (p : MvPolynomial (Fin 2) ℝ) (r : ℝ), 0 < r →
    (∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval p z w ≠ 0) →
    (∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → rotorBiEval p z w ≠ 0) →
    let R := rotorLogResponse (rotorBiEval p)
    0 ≤ (R 0 0).re ∧
    ∀ (x : ℝ) (w : ℂ), |x| ≤ r / 2 → ‖w‖ ≤ r / 2 →
      ‖R (x : ℂ) w‖ ≤ 16 * (R 0 0).re ∧ ‖R w (x : ℂ)‖ ≤ 16 * (R 0 0).re

/-- u.s1415.typreal, L6532–L6541. The response on a smaller bidisc is estimated
from `RotorLogOneSide.Stmt` by the two Fourier bounds. The Fourier integrands
are continuous on the compact period boxes. -/
def RotorLogPolynomialBounds.Stmt : Prop :=
  RotorLogOneSide.Stmt →
  ∀ (m : ℕ) (r : ℝ), 0 < r →
    ∃ C : ℝ, 0 < C ∧ ∀ p : MvPolynomial (Fin 2) ℝ,
      (∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval p z w ≠ 0) →
      (∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → rotorBiEval p z w ≠ 0) →
      let R := rotorLogResponse (rotorBiEval p)
      0 ≤ (R 0 0).re ∧
      ∀ a b : ℕ, a < m → b < m → ‖rotorMixedAtZero R a b‖ ≤ C * (R 0 0).re

/-- Mixed logarithmic derivative inequality at the radius fixed by m (L6542–L6545).
The first derivative on the right uses the real part before taking its negative. -/
def RotorMixedLogBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ f : ℂ → ℂ → ℂ, RotorBiApprox f →
    Differentiable ℂ (fun zw : ℂ × ℂ => f zw.1 zw.2) →
    (∀ z w : ℂ, ‖z‖ ≤ rotorComparisonRadius m → ‖w‖ ≤ rotorComparisonRadius m →
      ‖f z w - 1‖ < 1) →
    let L := fun z w => Complex.log (f z w)
    0 ≤ -(rotorMixedAtZero L 1 1).re ∧
    ∀ k l : ℕ, 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m →
      ‖rotorMixedAtZero L k l‖ ≤ C * (-(rotorMixedAtZero L 1 1).re)

/-- u.s1415.typreal, L6519 and L6542–L6545. Pass `RotorLogPolynomialBounds.Stmt`
to the limit on the zero-free bidisc, where the analytic logarithm at the origin
agrees locally with the chosen branch. No new integrals occur. -/
def RotorMixedDerivatives.Stmt : Prop :=
  RotorLogOneSide.Stmt → RotorLogPolynomialBounds.Stmt →
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ RotorMixedLogBound m C

end SigmaModel
