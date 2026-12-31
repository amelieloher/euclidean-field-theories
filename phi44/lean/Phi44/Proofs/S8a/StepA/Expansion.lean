module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S8a.StepA.Quadratic

/-!
# Splitting the first conditional moment

The perturbation splits into its fitted mass quadratic, the Wick
quartic and the remainder. Conditional expectations of the first two
are the polynomials from the Gaussian step terms (paper lines 2031–2042).
-/

open Matrix MeasureTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r g : ℝ} {H : TorusField (b * N) → ℝ}

/-- The separate integrability assumptions permit splitting the first
conditional moment, with a single field-independent constant. -/
public theorem stepA_expansion_split :
    let T := (b : ℝ)^2 * t
    let μ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
    let P := quarticPart b m (b * N) ν t g
    let Q := fun φ => ν * r * massQuad b m (b * N) ν t φ
    let R := stepVr b m (b * N) ν t r g H
    let R' := fun z => ∫ φ, R φ ∂μ z
    let W := fun z => jointCumulant (μ z) ![P, P]
    let E := fun z => rgStep b N H z - refQuad b (m + 1) N ν T z -
      (∫ φ, stepV b m (b * N) ν t H φ ∂μ z) + (1 / 2) * W z
    let A := (refCov b (m + 1) N ν T)⁻¹ + ((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν T
    (∀ z, Integrable P (μ z) ∧ Integrable Q (μ z) ∧ Integrable R (μ z)) →
    (∃ c, ∀ z, ∫ φ, Q φ ∂μ z =
      1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ refInvDerivT b (m + 1) N ν T *ᵥ z) + c) →
    (∃ c, ∀ z, ∫ φ, P φ ∂μ z = quarticPart b (m + 1) N ν T g z + c) →
    ∃ c, rgStep b N H = fun z =>
      (1 / 2 : ℝ) * (z ⬝ᵥ A *ᵥ z) + quarticPart b (m + 1) N ν T g z +
        R' z - (1 / 2) * W z + E z + c := by
  intro T μ P Q R R' W E A hi hQ hP
  obtain ⟨cQ, hQ⟩ := hQ
  obtain ⟨cP, hP⟩ := hP
  refine ⟨cQ + cP, funext fun z => ?_⟩
  have he (φ : TorusField (b * N)) : stepV b m (b * N) ν t H φ = P φ + (Q φ + R φ) :=
    congrFun (stepA_stepV_split ν t r g H) φ
  have hmean : ∫ φ, stepV b m (b * N) ν t H φ ∂μ z =
      (∫ φ, P φ ∂μ z) + (∫ φ, Q φ ∂μ z) + R' z := by
    obtain ⟨hp, hq, hr⟩ := hi z
    simp_rw [he]
    have hqr : Integrable (fun φ => Q φ + R φ) (μ z) := hq.add hr
    rw [integral_add hp hqr, integral_add hq hr]
    exact (add_assoc _ _ _).symm
  dsimp only [E, A, refQuad]
  rw [hmean, hQ, hP, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end Phi44.Proofs
