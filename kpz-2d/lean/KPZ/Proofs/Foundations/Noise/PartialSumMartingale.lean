module

public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Basic

/-! # Martingales from independent centred increments -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations.Noise

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The sums through index `n` are a martingale for the natural filtration. -/
theorem martingale_sum_range_succ {X : ℕ → Ω → E}
    (hm : ∀ i, StronglyMeasurable (X i)) (hind : iIndepFun X P)
    (hi : ∀ i, Integrable (X i) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    Martingale (fun n => ∑ i ∈ Finset.range (n + 1), X i) (Filtration.natural X hm) P := by
  let ℱ := Filtration.natural X hm
  let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), X i
  have had (n : ℕ) : StronglyMeasurable[ℱ n] (S n) := by
    refine Finset.stronglyMeasurable_sum _ fun i hi' => ?_
    exact (Filtration.stronglyAdapted_natural hm i).mono
      (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi')))
  have hsI (n : ℕ) : Integrable (S n) P :=
    integrable_finsetSum' _ fun i _ => hi i
  apply martingale_nat had hsI
  intro n
  have hcond := hind.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)
  have heq : S (n + 1) = S n + X (n + 1) := Finset.sum_range_succ _ _
  rw [heq]
  refine ((condExp_add (hsI n) (hi (n + 1)) (ℱ n)).trans ?_).symm
  rw [condExp_of_stronglyMeasurable (ℱ.le n) (had n) (hsI n)]
  filter_upwards [hcond] with ω hω
  change S n ω + P[X (n + 1) | ℱ n] ω = S n ω
  rw [hω, h0, add_zero]

end KPZ.Foundations.Noise
