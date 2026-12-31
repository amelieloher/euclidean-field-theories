module

public import KPZ.Statements.Foundations.GeneralProbability
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Paley–Zygmund inequality

`PaleyZygmund.Stmt`. Adapted from `paley_zygmund_lintegral` in
`DOZZ/GMC/SharpMoments/PaleyZygmund.lean` of https://github.com/scottnarmstrong/DOZZ
at `p = 2`, restated for the mean `E Z` itself and `θ ∈ [0, 1]` in `[0, ∞]`.
Proof: `E Z ≤ θ E Z + E[Z 1_{Z > θ E Z}]`; Cauchy–Schwarz bounds the last
term by `(E[Z²] P[Z > θ E Z])^{1/2}`; subtract the finite term and square.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

private theorem sq_le_of_holder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ≥0∞) (hZ : AEMeasurable Z P) (c : ℝ≥0∞) :
    (∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P) ^ 2 ≤ P {ω | c < Z ω} * ∫⁻ ω, Z ω ^ 2 ∂P := by
  have hAm : NullMeasurableSet {ω | c < Z ω} P := nullMeasurableSet_lt aemeasurable_const hZ
  have hg : AEMeasurable ({ω | c < Z ω}.indicator fun _ => (1 : ℝ≥0∞)) P :=
    aemeasurable_const.indicator₀ hAm
  have hmul : {ω | c < Z ω}.indicator Z = Z * {ω | c < Z ω}.indicator fun _ => (1 : ℝ≥0∞) := by
    funext ω
    by_cases h : c < Z ω <;> simp [h]
  have hpow : ∀ ω, ({ω | c < Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) =
      {ω | c < Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases h : c < Z ω <;> simp [h]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hZ hg
  simp_rw [hpow, lintegral_indicator_fun_one₀ hAm] at H
  rw [hmul]
  have H2 := pow_le_pow_left' H 2
  refine H2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (P _ ^ _)]
  simp_rw [← ENNReal.rpow_mul]
  norm_num [mul_comm]

public theorem paleyZygmund : PaleyZygmund.Stmt := by
  intro Ω _ P _ Z hZ hfin θ hθ
  set m := ∫⁻ ω, Z ω ∂P with hm
  set c := θ * m with hc
  have h1 : m ≤ c + ∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P := by
    calc m ≤ ∫⁻ ω, (c + {ω | c < Z ω}.indicator Z ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : c < Z ω
          · simp [h]
          · simpa [h] using not_lt.1 h
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have h2 : (1 - θ) * m ≤ ∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P := by
    rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul]
    exact tsub_le_iff_left.2 (by simpa [hc, add_comm] using h1)
  calc (1 - θ) ^ 2 * m ^ 2 = ((1 - θ) * m) ^ 2 := by rw [mul_pow]
    _ ≤ (∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P) ^ 2 := pow_le_pow_left' h2 2
    _ ≤ _ := sq_le_of_holder P Z hZ c

end KPZ.Foundations
