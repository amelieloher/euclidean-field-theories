module

public import KPZ.Defs.TrialOperators

/-! The one-step transfer in the recursion over smoothing times. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 6.6, One step.
A single family through degree K serves every truncation J, since in (6.8)
the operators are the degree-a coefficients of the single trial polynomial.
The action on tests is the one in the proof of Lemma 6.6, including marginalisation and the
rescaling of length and time. The scalar witnesses include the annular coefficients and the
coefficient bounds and remainder from Step 3. This identifies the operators
needed by the plane comparison and cancellations of Theorem 6.4.
A represents the stationary probability law; the equality at degree zero
specifies the shared free transfer. -/
def StationarySampleOneStep.Stmt : Prop :=
  ∀ (η : Mollifier) (K n : ℕ), ∃ c₀ u₀ C : ℝ, 0 < c₀ ∧ 0 < u₀ ∧ 0 < C ∧
    ∃ α : ℕ → ℕ → ℝ, (∀ m, 3 ≤ α m 0 ∧ StrictMono (α m)) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N → ∀ i m : ℕ, i < N → m ≤ n →
      let s := smoothingSchedule l T i
      let S := smoothingSchedule l T (i + 1)
      let δ := S - s
      let scale := Real.sqrt δ
      let D := fun q => Real.exp (-(α m q * N))
      let l' := ENNReal.ofReal (l.toReal / scale)
      ∃ (b : ℕ → ℕ → ℝ) (F : (a : ℕ) → PositionMeasures (m + 2*a) →ₗ[ℝ] PositionMeasures m),
        (∀ q a, a ≤ K → q ≤ K →
          |b q a| ≤ C * (1 + N) ^ C ∧ (a < q → b q a = 0) ∧
          ((∀ h < q, 2 * (d / scale) ≤ D h) → b q a = annularTrialCoefficient scale D q a)) ∧
        (∀ v : ℝ, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + N) ≤ c₀ →
          ∀ q J : ℕ, q ≤ J → J ≤ K →
            |(∏ h ∈ Finset.range q, trialStrength η (d/scale) v (D h)) -
                ∑ a ∈ Finset.range (J+1), referenceCoupling η d v ^ a * b q a| ≤
              C * (1 + N) ^ C * referenceCoupling η d v ^ (J + 1)) ∧
        (∀ a ≤ K, ∀ ν : PositionMeasures (m + 2*a), IsProjectedMeasure l ν →
          IsProjectedMeasure l (F a ν) ∧
          weightedVariation 1 (F a ν) ≤ ENNReal.ofReal (C * (1 + N) ^ C) * weightedVariation 1 ν ∧
          weightedVariation (scheduleWeight l T i) (F a ν) ≤
            ENNReal.ofReal (C * (1 + N) ^ C) * weightedVariation (scheduleWeight l T (i+1)) ν ∧
          (0 < a → IsSymmetricPositions ν → IsSymmetricPositions (F a ν) ∧ F a ν Set.univ = 0) ∧
          ∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
            integrateSigned (F a ν) f =
              ∑ q : Fin (a+1), b q a * integrateSigned ν
                (fun X => profileTrialTest η (d/scale) l' (s/δ) D
                  (fun Z => f (fun j => scale • Z j)) q 1 0
                  (fun j => scale⁻¹ • X (Fin.castLE (by omega) j)))) ∧
        (∀ ν : PositionMeasures (m+2*0), IsProjectedMeasure l ν →
          IsFreeTransfer l s S ν (F 0 ν)) ∧
        ∀ v : ℝ, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + N) ≤ c₀ →
          ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
          ∀ (A : PositionMeasures m) (B : (a : ℕ) → PositionMeasures (m+2*a)),
            IsStationarySampleLaw μ l s A →
            (∀ a ≤ K, IsStationarySampleLaw μ l S (B a)) →
            ∀ J ≤ K, weightedVariation 1
              (A - ∑ a ∈ Finset.range (J+1), referenceCoupling η d v ^ a • F a (B a)) ≤
              ENNReal.ofReal (C * (1 + N) ^ C * (referenceCoupling η d v ^ (J+1) +
                referenceCoupling η d v * Real.exp (-(N : ℝ))))

end KPZ
