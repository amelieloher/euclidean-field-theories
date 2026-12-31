module

public import KPZ.Defs.WeakExpansion

/-! Exponential contraction along the torus smoothing schedule. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 6.5, Contraction of mass zero.
For 1 ≤ n, the free transfer from s_j back to s_i is bounded from W_j to W_i, with an
additional factor exp(-c(j-i)) for mass zero. The exponent is absolute, and the prefactor
depends only on n. The transfer is identified by its action on bounded periodic tests.
The output measure exists and is supported on canonical torus representatives. -/
def WeightedFreeTransferContraction.Stmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ℕ, i ≤ j →
      ∀ ν : SignedMeasure (Fin n → Plane), IsProjectedMeasure l ν →
      ∃ ν' : SignedMeasure (Fin n → Plane),
        IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T j) ν ν' ∧
        weightedVariation (scheduleWeight l T i) ν' ≤
          ENNReal.ofReal C * weightedVariation (scheduleWeight l T j) ν ∧
        (ν Set.univ = 0 →
          weightedVariation (scheduleWeight l T i) ν' ≤
            ENNReal.ofReal (C * Real.exp (-c * (j - i : ℝ))) *
              weightedVariation (scheduleWeight l T j) ν)

end KPZ
