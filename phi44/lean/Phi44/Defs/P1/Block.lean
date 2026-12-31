module

public import Phi44.Defs.P1.Critical

/-!
# The coupling at scale `ℓ_m` measured in the spins (e.tildeg)

Paper `paper/phi44.tex`, lines 148–157.

* `blockAverage b m φ = S_m = ℓ_m^{-3} ∑_{|x|_∞ < ℓ_m/2} φ(x)` with `ℓ_m = b^m` (line 151).
* `blockIntegral = I = ∫_{ℝ⁴} (∫_{[-1/2,1/2]⁴} dy / (4π²|x−y|²))⁴ dx` (line 155). The inner integrand is `0` at `y = x` (a null
  set). Two Bochner integrals, junk value `0` if an integrand were not integrable. `BlockIntegralIsFinitePositive` is the
  condition that makes it the paper's number (both integrands integrable, `I > 0`; the paper proves `0 < I < ∞` in the proof
  of Theorem 11.8, line 3791, Step 3); it is the background statement `Phi44.BlockIntegralWellDefined.Stmt` and is asserted by
  Theorem B.
* `renormalizedCoupling g b m = g̃_m = −ν_∞²/(6I) (E[S_m⁴] − 3E[S_m²]²)` under the law of the critical field (line 151). The block
  side `b` is an explicit argument: it is the number fixed at line 148, shared by every statement that uses it as a parameter.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

/-- The block average `S_m = ℓ_m^{-3} ∑_{|x|_∞ < ℓ_m/2} φ(x)` with `ℓ_m = b^m` (e.tildeg, line 151). -/
def blockAverage (b m : ℕ) (φ : Field) : ℝ :=
  ((b : ℝ) ^ m)⁻¹ ^ 3 * ∑ x ∈ centredBlock (b ^ m), φ x

/-- The unit cube `[-1/2, 1/2]⁴`. -/
def unitCube : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

/-- The number `I = ∫_{ℝ⁴} (∫_{[-1/2,1/2]⁴} dy/(4π²|x−y|²))⁴ dx` (line 155). -/
def blockIntegral : ℝ :=
  ∫ x : Fin 4 → ℝ, (∫ y in unitCube, (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) ^ 4

/-- Well-definedness of `I`: the inner integrand is integrable on the unit cube for every `x`, the fourth power of the inner
integral is integrable on `ℝ⁴`, and `I > 0` (proof of Theorem 11.8, line 3791). -/
def BlockIntegralIsFinitePositive : Prop :=
  (∀ x : Fin 4 → ℝ, IntegrableOn (fun y => (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) unitCube) ∧
    Integrable (fun x : Fin 4 → ℝ => (∫ y in unitCube, (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) ^ 4) ∧
    0 < blockIntegral

/-- The coupling at scale `ℓ_m = b^m`: `g̃_m = −ν_∞²/(6I) (E[S_m⁴] − 3E[S_m²]²)` at the critical mass (e.tildeg, line 151). -/
def renormalizedCoupling (g : ℝ) (b m : ℕ) : ℝ :=
  -(stiffness g ^ 2 / (6 * blockIntegral)) *
    ((∫ φ, blockAverage b m φ ^ 4 ∂criticalLaw g) - 3 * (∫ φ, blockAverage b m φ ^ 2 ∂criticalLaw g) ^ 2)

end Phi44
