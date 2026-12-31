module

public import Phi44.Defs.P1.GaussianCoupling

/-!
# Theorem C (`t.couple`, paper line 174): coupling with a Gaussian field
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace Phi44

/-- **Theorem C** (`t.couple`, paper `phi44.tex` line 174, *Coupling with a Gaussian field*).

Paper: "For `g` sufficiently small there is a translation invariant coupling of `φ` with a centred Gaussian field `ψ` of
covariance `ν_∞^{-1} G₀` such that, for every finitely supported `v : ℤ⁴ → ℝ`,
`E[|∑_x v(x)(φ(x) − ψ(x))|²] ≤ C ∫_{[-π,π]⁴} |v̂(p)|²/ω(p) (g^{-1} + log(2 + |p|^{-1}))^{-2} dp`.
The same holds, on the same probability space, for a Gaussian field with the covariance of `φ` in place of `ψ`."

Differences of form, with reasons.
* The coupling is a law `P` of a triple `(φ, ψ, ψ')` of fields on `ℤ⁴`: the first marginal is the critical law, the second the
  centred Gaussian field with covariance `ν_∞^{-1}G₀(x − y)`, the third the centred Gaussian field with the covariance of `φ`;
  "translation invariant" is invariance of `P` under the simultaneous translations (line 3348). One law for all `v` and both
  fields.
* "Centred Gaussian field of covariance `K`" is `IsCenteredGaussianField` (symmetric kernel, nonnegative quadratic form,
  normal laws of all finite pairings).
* The conclusion contains `CriticalObjectsWellDefined g` (the critical law exists, `ν_∞` is a positive limit,
  `G₀` is not a junk integral). The paper's `ν_∞` is that of the flow (line 3358); that it is `stiffness g` is
  `Phi44.FlowStiffnessEq.Stmt`.
* `C` is chosen before `g` (line 119: no subscript). The block side `b` is fixed and does not appear.
* Both sides are lower Lebesgue integrals of nonnegative functions (no junk value of a Bochner integral). The integrand on the
  right is `0` at `p = 0` (a null set). `|p|` is the Euclidean norm.
-/
def GaussianCouplingBound.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalObjectsWellDefined g ∧ ∃ P : Measure (Field × Field × Field),
      IsProbabilityMeasure P ∧ IsShiftInvariant P ∧
      P.map Prod.fst = criticalLaw g ∧
      IsCenteredGaussianField (P.map fun t => t.2.1) (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
      IsCenteredGaussianField (P.map fun t => t.2.2) (criticalCovariance g) ∧
      ∀ v : Site →₀ ℝ,
        let rhs : ℝ≥0∞ := ENNReal.ofReal C * ∫⁻ p in brillouinZone,
          ENNReal.ofReal (‖latticeFourier v p‖ ^ 2 / latticeSymbol p *
            ((g⁻¹ + log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.1) ^ 2) ∂P) ≤ rhs ∧
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂P) ≤ rhs

end Phi44
