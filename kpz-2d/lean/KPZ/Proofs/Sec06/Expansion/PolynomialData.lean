module

public import KPZ.Proofs.Sec06.Expansion.Polynomial
public import KPZ.Proofs.Sec06.Futures.Operators
public import KPZ.Proofs.Sec06.Expansion.FreeLaw

/-! The structural information about the finite polynomial used in the
period and cutoff comparison, Steps 1, 2 and 4 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial

/-- The trial test of inserting order `q) and discarding unused positions. -/
@[expose] public noncomputable def intervalTrialTerm (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (s S : ℝ) (D : ℕ → ℝ) {m : ℕ} (a : ℕ)
    (f : (Fin m → Plane) → ℝ) (q : Fin (a+1)) (X : Fin (m+2*a) → Plane) : ℝ :=
  let δ := S-s
  let scale := Real.sqrt δ
  profileTrialTest η (d/scale) (ENNReal.ofReal (l.toReal/scale)) (s/δ) D
    (fun Z => f (fun j => scale • Z j)) q 1 0
    (fun j => scale⁻¹ • X (Fin.castLE (by omega) j))

/-- The finite polynomial together with its trial actions. The action fields
only concern projected inputs, as required in the polynomial. -/
public structure PolynomialData (η : Mollifier) (K n : ℕ) (A : ℝ)
    (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ)
    (d : ℝ) (l : ℝ≥0∞) (T : ℝ) (N n₀ n₁ n₂ r₁ r₂ : ℕ)
    (P : ℕ → PositionMeasures (n₀+n₁+n₂)) where
  intervalMap : ℕ → (m a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m
  outputMap : (a : ℕ) → PositionMeasures (n₀+n₁+n₂+2*a) →ₗ[ℝ] PositionMeasures (n₀+n₁+n₂)
  intervalScalar : ℕ → ℕ → ℕ → ℕ → ℝ
  outputScalar : ℕ → ℕ → ℕ → ℝ
  polynomial : P = observationPolynomialCoefficient intervalMap outputMap
    (freePositions l (smoothingSchedule l T N)) N
  interval : ∀ i m, i < N → m ≤ n + 2*K →
    let s := smoothingSchedule l T i
    let S := smoothingSchedule l T (i+1)
    let scale := Real.sqrt (S-s)
    let D (q : ℕ) := Real.exp (-(αs m q * N))
    ∀ a ≤ K,
      (∀ q ≤ a, |intervalScalar i m q a| ≤ A * (1+(N:ℝ))^A ∧
        ((∀ h < q, 2*(d/scale) ≤ D h) →
          intervalScalar i m q a = annularTrialCoefficient scale D q a)) ∧
      ∀ ν : PositionMeasures (m+2*a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (intervalMap i m a ν) ∧
        ∀ f ∈ unitTests l m, integrateSigned (intervalMap i m a ν) f =
          ∑ q : Fin (a+1), intervalScalar i m q a * integrateSigned ν
            (intervalTrialTerm η d l s S D a f q)
  intervalZero : ∀ i m, i < N → m ≤ n + 2*K →
    ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i+1)) ν
        (intervalMap i m 0 ν)
  output : let D₁ (q : ℕ) := Real.exp (-(αo n₁ r₁ q * N))
    let D₂ (q : ℕ) := Real.exp (-(αo n₂ r₂ q * N))
    ∀ a ≤ K,
      (∀ q₁ q₂, q₁+q₂ ≤ a → |outputScalar q₁ q₂ a| ≤ A * (1+(N:ℝ))^A ∧
        ((∀ h < q₁, 2*d ≤ D₁ h) → (∀ h < q₂, 2*d ≤ D₂ h) →
          outputScalar q₁ q₂ a = ∑ j ∈ Finset.range (a+1),
            annularTrialCoefficient 1 D₁ q₁ j * annularTrialCoefficient 1 D₂ q₂ (a-j))) ∧
      ∀ ν : PositionMeasures (n₀+n₁+n₂+2*a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (outputMap a ν) ∧
        ∀ f ∈ unitTests l (n₀+n₁+n₂), integrateSigned (outputMap a ν) f =
          integrateSigned ν (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a outputScalar f)

end KPZ.Expansion
