module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exceptional sets for `SpinRoughAction`

The probability bound in L3271–L3274 gives every finite moment at a common strength threshold.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinRough

theorem norm_le_on_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p) {f : Ω → ℝ}
    (hf : StronglyMeasurable f) {good : Set Ω} (hg : MeasurableSet good)
    {G B Q : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hgood : ∀ x ∈ good, |f x| ≤ G) (hbad : ∀ x ∉ good, |f x| ≤ B)
    (hprob : μ goodᶜ ≤ ENNReal.ofReal Q) :
    eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (G + B * Q ^ (1 / (p : ℝ))) := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (by exact_mod_cast hp))
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpow : 0 ≤ 1 / (p : ℝ) := by positivity
  let a : Ω → ℝ := fun _ => G
  let d : Ω → ℝ := goodᶜ.indicator fun _ => B
  calc
    eLpNorm f p μ ≤ eLpNorm (a + d) p μ := by
      apply eLpNorm_mono hf.aestronglyMeasurable
      intro x
      by_cases hx : x ∈ good
      · simpa [a, d, hx, Real.norm_eq_abs, abs_of_nonneg hG] using hgood x hx
      · have hx' : x ∈ goodᶜ := hx
        simpa [a, d, hx', Real.norm_eq_abs, abs_of_nonneg (add_nonneg hG hB)]
          using (hbad x hx).trans (le_add_of_nonneg_left hG)
    _ ≤ eLpNorm a p μ + eLpNorm d p μ := eLpNorm_add_le hp₁
    _ ≤ ENNReal.ofReal (G + B * Q ^ (1 / (p : ℝ))) := by
      rw [ENNReal.ofReal_add hG (by positivity), ENNReal.ofReal_mul hB]
      apply add_le_add
      · rw [eLpNorm_const G hp₀ (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one]
        simp [Real.enorm_eq_ofReal, hG]
      · rw [eLpNorm_indicator_const hg.compl.nullMeasurableSet hp₀ ENNReal.coe_ne_top,
          ← ENNReal.ofReal_rpow_of_nonneg hQ hpow]
        rw [Real.enorm_eq_ofReal hB, ENNReal.coe_toReal]
        exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hprob hpow) zero_le

theorem exp_tail_power {b s c : ℝ} (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hlog : Real.log b / 2 ≤ s) (hc : 0 < c) (a M : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    b ^ a * Real.exp (-c * s ^ k) ≤
      Real.exp ((a + M) ^ 2 / c) * b ^ (-M) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hx := Real.log_nonneg hb
  have hsq : (Real.log b) ^ 2 / 4 ≤ s ^ k := by
    calc
      _ = (Real.log b / 2) ^ 2 := by ring
      _ ≤ s ^ 2 := by gcongr
      _ ≤ s ^ k := pow_le_pow_right₀ hs hk
  have hquad : (a + M) * Real.log b - c * (Real.log b ^ 2 / 4) ≤ (a + M) ^ 2 / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith [sq_nonneg (c * Real.log b / 2 - (a + M))]
  rw [Real.rpow_def_of_pos hb₀, Real.rpow_def_of_pos hb₀, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hquad, mul_le_mul_of_nonneg_left hsq hc.le]

theorem score_moment_bound (M d A B E c c' : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hE : 0 < E) (hc : 0 < c) (hc' : 0 < c') :
    ∃ C : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < C p) ∧
    ∀ (p : ℝ≥0) (_ : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {f : Ω → ℝ} (_hf : StronglyMeasurable f)
      {good : Set Ω} (_hg : MeasurableSet good) {b s t : ℝ}
      (_hb : 1 ≤ b) (_hs : 1 ≤ s) (_ht : 1 ≤ t) (_hs' : Real.log b / 2 ≤ s)
      (_ht' : Real.log b / 2 ≤ t)
      (_hgood : ∀ x ∈ good, |f x| ≤ A * (b ^ d * Real.exp (-c * s ^ 3)))
      (_hbad : ∀ x ∉ good, |f x| ≤ B * b ^ d)
      (_hprob : μ goodᶜ ≤ ENNReal.ofReal (E * Real.exp (-c' * t ^ 12))),
      eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C p * b ^ (-M)) := by
  let C : ℝ≥0 → ℝ := fun p => A * Real.exp ((d + M) ^ 2 / c) +
    (B * E ^ (1 / (p : ℝ))) * Real.exp ((d + M) ^ 2 / (c' / (p : ℝ)))
  have hCp : ∀ p ≥ 1, 0 < C p := by
    intro p _
    dsimp [C]
    positivity
  refine ⟨C, hCp, ?_⟩
  intro p hp Ω _ μ _ f hf good hg b s t hb hs ht hs' ht' hgood hbad hprob
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
  have hG := exp_tail_power hb hs hs' hc d M (k := 3) (by decide)
  have hB' := exp_tail_power hb ht ht' (div_pos hc' hp') d M (k := 12) (by decide)
  refine (norm_le_on_good hp hf hg (by positivity) (by positivity) (by positivity)
    hgood hbad hprob).trans (ENNReal.ofReal_le_ofReal ?_)
  have he (r : ℝ) : (E * Real.exp r) ^ (1 / (p : ℝ)) =
      E ^ (1 / (p : ℝ)) * Real.exp (r / p) := by
    rw [Real.mul_rpow hE.le (Real.exp_pos _).le, ← Real.exp_mul,
      show r * (1 / (p : ℝ)) = r / p by ring]
  rw [he, show -c' * t ^ 12 / (p : ℝ) = -(c' / (p : ℝ)) * t ^ 12 by ring]
  calc
    _ = A * (b ^ d * Real.exp (-c * s ^ 3)) +
        (B * E ^ (1 / (p : ℝ))) * (b ^ d * Real.exp (-(c' / (p : ℝ)) * t ^ 12)) := by ring
    _ ≤ A * (Real.exp ((d + M) ^ 2 / c) * b ^ (-M)) +
        (B * E ^ (1 / (p : ℝ))) * (Real.exp ((d + M) ^ 2 / (c' / (p : ℝ))) * b ^ (-M)) :=
      add_le_add (mul_le_mul_of_nonneg_left hG hA.le)
        (mul_le_mul_of_nonneg_left hB' (by positivity))
    _ = _ := by dsimp [C]; ring

end SigmaModel.SpinRough

