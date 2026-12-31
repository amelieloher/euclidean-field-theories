module

public import Phi44.Statements.S8a.Interp

/-!
# Transport of the first conditional moment

The derivatives of the remainder's conditional mean come from
interpolation and the Gaussian index contraction (paper line 2041).
-/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r A : ℝ}

/-- The parts of the conditional Gaussian differentiation identity read
for the remainder. -/
@[expose] public def StepAMeanIdentity (k : ℕ) (R : TorusField (b * N) → ℝ)
    (μ : TorusField N → Measure (TorusField (b * N))) : Prop :=
  let U := fun z => ∫ φ, R φ ∂μ z
  (∀ z, Integrable R (μ z)) ∧ ContDiff ℝ ∞ U ∧
  (∀ xs : Fin k → TorusSite (b * N), Integrable (fun φ => derivEntry k R φ xs)
    (refLaw b m (b * N) ν t)) ∧
  ∀ ys : Fin k → TorusSite N,
    (∀ z,
      Integrable (fun φ => contractJ b m N ν t (derivEntry k R φ) ys) (μ z) ∧
      derivEntry k U z ys = ∫ φ, contractJ b m N ν t (derivEntry k R φ) ys ∂μ z) ∧
    Integrable (fun z => derivEntry k U z ys) (refLaw b (m + 1) N ν ((b : ℝ)^2 * t)) ∧
    refAvgDeriv b (m + 1) N ν ((b : ℝ)^2 * t) k U ys =
      contractJ b m N ν t (refAvgDeriv b m (b * N) ν t k R) ys

/-- The factor from the contraction at any fixed derivative order. -/
public theorem stepA_transport_bound {R : TorusField (b * N) → ℝ}
    {k : ℕ} {B : ℝ} (hRc : ContDiff ℝ k R)
    (hRb : DerivBound r k R A)
    (hM : StepAMeanIdentity (m := m) (ν := ν) (t := t) k R
      (fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z))
    (hTransport : ∀ F : TorusField (b * N) → (Fin k → TorusSite (b * N)) → ℝ,
      (∀ xs, Measurable fun φ => F φ xs) → (∀ φ xs, |F φ xs| ≤ A * envGrowth r 1 xs φ) →
      ∀ (z : TorusField N) (ys : Fin k → TorusSite N),
        |∫ φ, contractJ b m N ν t (F φ) ys ∂conditionalLaw b (refQuad b m (b * N) ν t) z| ≤
          B * envGrowth (2 * r) 1 ys z) :
    DerivBound (2 * r) k (fun z => ∫ φ, R φ ∂conditionalLaw b (refQuad b m (b * N) ν t) z) B := by
  intro z ys
  have hMeas (xs : Fin k → TorusSite (b * N)) : Measurable (fun φ => derivEntry k R φ xs) :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (xs i) 1)).continuous.comp
      (hRc.continuous_iteratedFDeriv le_rfl)).measurable
  have hh := hTransport (derivEntry k R) hMeas hRb z ys
  exact (congrArg abs ((hM.2.2.2 ys).1 z).2).le.trans hh

end Phi44.Proofs
