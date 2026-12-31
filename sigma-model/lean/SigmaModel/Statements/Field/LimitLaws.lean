module

public import SigmaModel.Defs.Field.Paths
public import SigmaModel.Statements.Bg.Paths.Isonormal

/-! # u.s1719.limit-path (L496–L504, L8208, L8236, L8266, L8295–L8297)

The law of the limit field given its direction, and the uniqueness of its continuous versions.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- u.s1719.limit-path and l.field.coupling (L499–L504, L8208, L8236). Given the direction,
finitely many integrals `√2 Π_E W(a_j)` are centred Gaussian with covariance `2 Π_E ∫ a_j a_k`.
The profiles are arbitrary square integrable functions, so the statement serves `limitKernel`
and its restrictions to `u ≥ -S` and `u < -S`. Proof: `Bg.NoiseOfCharFun.Stmt` (independence)
and `IsLimitData.charFun` at fixed direction. -/
def FieldLimitLaw.Stmt : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
    ∀ (m : ℕ) (a : Fin m → ℝ × E2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
      (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × E2))) → Measurable φ → (∃ C, ∀ z, ‖φ z‖ ≤ C) →
      ∫ o, φ (E o) * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j)
          (√2 • (W (a j) o - inner ℝ (E o) (W (a j) o) • E o)) : ℝ) : ℂ)) ∂P =
        ∫ o, φ (E o) * Complex.exp ((-(∑ j, ∑ k, (inner ℝ (ξ j) (ξ k) -
          inner ℝ (E o) (ξ j) * inner ℝ (E o) (ξ k)) * ∫ z, a j z * a k z) : ℝ) : ℂ) ∂P

/-- u.s1719.limit-path (L8266, L8295–L8297), uniqueness of the continuous cutoff version.
Use countably many separating Schwartz tests and a countable dense set of times.
Pairings are continuous in the Bessel norm and both paths are continuous in time.
The comparisons are a.e. identities of measurable scalar evaluations on a countable
family, supplied by `IsLimitPath`. -/
def FieldCutoffVersionUnique.Stmt : Prop :=
  ∀ (n : ℕ) (ε T : ℝ), 0 < ε → 0 < T →
    ∀ (h χ : E2 → ℝ), HasCompactSupport χ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) (Y Y' : Ω → PathSpace n ε T),
    IsLimitPath P E W h χ Y → IsLimitPath P E W h χ Y' → Y =ᵐ[P] Y'

/-- u.s1719.limit-path (L8266), uniqueness of the finite-profile modification.
Take the countable intersection of the given a.e. identities at a dense set of times.
Continuity extends the equality to the entire interval, including both endpoints. -/
def FieldProfileVersionUnique.Stmt : Prop :=
  ∀ (n k : ℕ) (T : ℝ), 0 < T → ∀ (h : E2 → ℝ) (f : Fin k → E2 → ℝ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) (Y Y' : Ω → ProfilePath n k T),
    IsLimitProfilePath P E W h f Y → IsLimitProfilePath P E W h f Y' → Y =ᵐ[P] Y'

end SigmaModel
