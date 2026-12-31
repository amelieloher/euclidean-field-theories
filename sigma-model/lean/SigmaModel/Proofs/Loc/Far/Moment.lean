module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Exceptional-set integration and polynomial absorption for LocDerivativeFar (L3017–L3021). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFar

/-- A uniform deterministic bound and a sharper bound on a measurable event. -/
theorem momentWithException {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {bad : Set Ω} {p A B m : ℝ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hf : Measurable f) (hbad : MeasurableSet bad) (hμ : μ bad ≤ ENNReal.ofReal m)
    (hall : ∀ q, |f q| ≤ B) (hgood : ∀ q ∉ bad, |f q| ≤ A) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A + B * m ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ht : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : 0 ≤ 1 / p := by positivity
  let majorant : Ω → ℝ := (fun _ => A) + bad.indicator (fun _ => B)
  have hdom (q : Ω) : ‖f q‖ ≤ ‖majorant q‖ := by
    by_cases hq : q ∈ bad
    · simpa [majorant, Real.norm_eq_abs, Set.indicator_of_mem hq, abs_of_nonneg hB,
        abs_of_nonneg (add_nonneg hA hB)] using (hall q).trans (le_add_of_nonneg_left hA)
    · simpa [majorant, Real.norm_eq_abs, Set.indicator_of_notMem hq, abs_of_nonneg hA]
        using hgood q hq
  calc
    _ ≤ eLpNorm majorant (ENNReal.ofReal p) μ := eLpNorm_mono hf.aestronglyMeasurable hdom
    _ ≤ eLpNorm (fun _ : Ω => A) (ENNReal.ofReal p) μ +
        eLpNorm (bad.indicator (fun _ => B)) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
    _ = ENNReal.ofReal A + ENNReal.ofReal B * μ bad ^ (1 / p) := by
      rw [eLpNorm_const _ h0 (IsProbabilityMeasure.ne_zero μ),
        eLpNorm_indicator_const hbad.nullMeasurableSet h0 ht, ENNReal.toReal_ofReal hp0.le]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hA,
        Real.enorm_eq_ofReal hB]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B * ENNReal.ofReal m ^ (1 / p) := by
      gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hm hc, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add hA (by positivity)]

/-- A power of the stiffness is absorbed by half the exponential if the distance variable
already dominates the stiffness. -/
theorem stiffnessPowerAbsorption (r : ℕ) {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : b ≤ R) :
    b ^ r * Real.exp (-(a * R)) ≤
      (r.factorial : ℝ) * (2 / a) ^ r * Real.exp (-(a / 2 * R)) := by
  have hhalf : 0 < a / 2 := by positivity
  have hpower : b ^ r ≤ (r.factorial : ℝ) * (2 / a) ^ r * Real.exp (a / 2 * R) := by
    have h := Real.pow_div_factorial_le_exp (a / 2 * R) (mul_nonneg hhalf.le (hb.trans hR)) r
    have h' : (a / 2 * b) ^ r ≤ Real.exp (a / 2 * R) * r.factorial :=
      (pow_le_pow_left₀ (mul_nonneg hhalf.le hb)
        (mul_le_mul_of_nonneg_left hR hhalf.le) r).trans ((div_le_iff₀ (by positivity)).mp h)
    rw [mul_pow, ← le_div_iff₀' (pow_pos hhalf _), div_eq_mul_inv, ← inv_pow, inv_div] at h'
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h'
  calc
    _ ≤ ((r.factorial : ℝ) * (2 / a) ^ r * Real.exp (a / 2 * R)) *
        Real.exp (-(a * R)) := mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A distance-dependent exceptional probability contributes its p-th root. The two exponential
rates remain uniform over the period and over the number of marked bonds. -/
theorem exponentialMomentWithException {p A B C a c : ℝ} (hp : 1 ≤ p)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : 0 < a) (hc : 0 < c) (r s : ℕ) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {b R : ℝ}, 1 ≤ b → b ≤ R → ∀ {f : Ω → ℝ} {bad : Set Ω},
      Measurable f → MeasurableSet bad → μ bad ≤ ENNReal.ofReal (C * Real.exp (-(c * R))) →
      (∀ q, |f q| ≤ B * b ^ r) →
      (∀ q ∉ bad, |f q| ≤ A * b ^ s * Real.exp (-(a * R))) →
      eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C' * Real.exp (-(c' * R))) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  let C₁ := A * ((s.factorial : ℝ) * (2 / a) ^ s)
  let C₂ := B * C ^ (1 / p) * ((r.factorial : ℝ) * (2 / (c / p)) ^ r)
  let c' := min (a / 2) (c / p / 2)
  refine ⟨c', C₁ + C₂, lt_min (by positivity) (by positivity), by
    dsimp [C₁, C₂]
    positivity, ?_⟩
  intro Ω _ μ _ b R hb hR f bad hf hbad hμ hall hgood
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hR' : 0 ≤ R := hb'.trans hR
  refine (momentWithException hp (by positivity) (by positivity) (by positivity) hf hbad hμ
    hall hgood).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (C * Real.exp (-(c * R))) ^ (1 / p) =
      C ^ (1 / p) * Real.exp (-((c / p) * R)) := by
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have H₁ := mul_le_mul_of_nonneg_left (stiffnessPowerAbsorption s ha hb' hR) hA.le
  have H₂ := mul_le_mul_of_nonneg_left
    (stiffnessPowerAbsorption r (div_pos hc hp') hb' hR)
    (show 0 ≤ B * C ^ (1 / p) by positivity)
  have hrate (d : ℝ) (hd : c' ≤ d) : Real.exp (-(d * R)) ≤ Real.exp (-(c' * R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd hR'))
  rw [hpow, add_mul]
  apply add_le_add
  · have H := mul_le_mul_of_nonneg_left (hrate (a / 2) (min_le_left _ _))
      (show 0 ≤ C₁ by dsimp [C₁]; positivity)
    exact (by simpa only [C₁, mul_assoc] using H₁ :
      A * b ^ s * Real.exp (-(a * R)) ≤ C₁ * Real.exp (-(a / 2 * R))).trans H
  · have H := mul_le_mul_of_nonneg_left (hrate (c / p / 2) (min_le_right _ _))
      (show 0 ≤ C₂ by dsimp [C₂]; positivity)
    exact (by simpa only [C₂, mul_assoc, mul_left_comm, mul_comm] using H₂ :
      B * b ^ r * (C ^ (1 / p) * Real.exp (-(c / p * R))) ≤
        C₂ * Real.exp (-(c / p / 2 * R))).trans H

end SigmaModel.LocFar
