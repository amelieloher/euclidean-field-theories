module

public import SigmaModel.Proofs.Cal.EntropyTransfer.Variation
public import Mathlib.Analysis.Complex.Exponential

/-!
# Numerical bounds of the entropy transfer
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4795–4801: the means over the
windows and the two square roots of the relative entropies.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

/-- The mean distance over a family of windows is at most one. -/
theorem mean_tv_le_one {m : ℕ} (hm : 0 < m) {X : Fin m → Type*} [∀ a, MeasurableSpace (X a)]
    (μ ν : ∀ a, Measure (X a)) (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hν : ∀ a, IsProbabilityMeasure (ν a)) :
    (∑ a, (Bg.tv (μ a) (ν a)).toReal) / m ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hm)]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun a _ => ?_).trans (by simp)
  have := hμ a
  have := hν a
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using tv_le_one_of_prob (μ a) (ν a))

/-- A large constant covers the radii below the threshold. -/
theorem one_le_exp_term {C c : ℝ} (hc : 0 ≤ c) {s₀ radius : ℕ} (hC : Real.exp (c * s₀) ≤ C)
    (h : radius ≤ s₀) : 1 ≤ C * Real.exp (-c * radius) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have : (radius : ℝ) ≤ s₀ := by exact_mod_cast h
  nlinarith

/-- The two entropy errors of the colour classes, per window. -/
theorem sqrt_mean_le {m N : ℕ} (hm : 0 < m) {x y Cs : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hCs : 8 * (N : ℝ) ≤ Cs) :
    (2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y))) / m ≤
      Real.sqrt (Cs * (x + y) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  have ha := Real.sq_sqrt (mul_nonneg hN (mul_nonneg hm'.le hx))
  have hb := Real.sq_sqrt (mul_nonneg hN (mul_nonneg hm'.le hy))
  have h2 : (2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y))) ^ 2 ≤
      8 * N * m * (x + y) := by
    nlinarith [sq_nonneg (Real.sqrt (N * (m * x)) - Real.sqrt (N * (m * y)))]
  rw [div_pow, div_le_div_iff₀ (by positivity) hm']
  have h3 : 8 * (N : ℝ) * m * (x + y) ≤ Cs * m * (x + y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hm'.le) (add_nonneg hx hy)
  have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) hm'.le
  nlinarith

/-- Assembly of the forward bound from the sum over the windows. -/
theorem forward_final {m N : ℕ} (hm : 0 < m) {L I x y Cs C p q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hCs : 8 * (N : ℝ) ≤ Cs) (hC : 4 ≤ C) (hp : 0 ≤ p) (hpq : p ≤ q)
    (h : L ≤ I + 2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y)) + 4 * m * p) :
    L / m ≤ I / m + C * q + Real.sqrt (Cs * (x + y) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sqrt_mean_le hm hx hy hCs
  have h2 : L / m ≤ I / m + 4 * p +
      (2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y))) / m := by
    rw [div_le_iff₀ hm']
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have h4 : 4 * p ≤ C * q := mul_le_mul hC hpq hp (by linarith)
  linarith

/-- Assembly of the reverse bound from the sum over the windows. -/
theorem reverse_final {m : ℕ} (hm : 0 < m) {L I x y Cr Cs C B d q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hCr : 0 ≤ Cr) (hCs : 2 * Cr ≤ Cs)
    (hC : 2 * B + 2 * d ≤ C * q)
    (h : L ≤ I + m * (B + Real.sqrt (Cr * x / m)) + m * d +
      (m * (B + Real.sqrt (Cr * y / m)) + m * d)) :
    L / m ≤ I / m + C * q + Real.sqrt (Cs * (x + y) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Real.sqrt (Cr * x / m) + Real.sqrt (Cr * y / m) ≤
      Real.sqrt (Cs * (x + y) / m) := by
    refine Real.le_sqrt_of_sq_le ?_
    have ha := Real.sq_sqrt (div_nonneg (mul_nonneg hCr hx) hm'.le)
    have hb := Real.sq_sqrt (div_nonneg (mul_nonneg hCr hy) hm'.le)
    have h2 : (Real.sqrt (Cr * x / m) + Real.sqrt (Cr * y / m)) ^ 2 ≤
        2 * (Cr * x / m) + 2 * (Cr * y / m) := by
      nlinarith [sq_nonneg (Real.sqrt (Cr * x / m) - Real.sqrt (Cr * y / m))]
    refine h2.trans ?_
    have h3 : 2 * Cr * (x + y) ≤ Cs * (x + y) :=
      mul_le_mul_of_nonneg_right hCs (add_nonneg hx hy)
    calc 2 * (Cr * x / m) + 2 * (Cr * y / m) = 2 * Cr * (x + y) / m := by ring
      _ ≤ Cs * (x + y) / m := div_le_div_of_nonneg_right h3 hm'.le
  have h2 : L / m ≤ I / m + (2 * B + 2 * d) +
      (Real.sqrt (Cr * x / m) + Real.sqrt (Cr * y / m)) := by
    rw [div_le_iff₀ hm']
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  linarith

/-- Assembly of the chord bound from the sum over the windows. -/
theorem chord_final {m N : ℕ} (hm : 0 < m) {L I x y Cf Cs C p : ℝ} (hI : 0 ≤ I)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hCf : Cf ≤ Cs) (hCs : 8 * (N : ℝ) ≤ Cs) (hC : 4 ≤ C)
    (hp : 0 ≤ p)
    (h : L ≤ Cf * I + 2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y)) + 4 * m * p) :
    L / m ≤ Cs * I / m + C * p + Real.sqrt (Cs * (x + y) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sqrt_mean_le hm hx hy hCs
  have h2 : L / m ≤ Cf * I / m + 4 * p +
      (2 * Real.sqrt (N * (m * x)) + 2 * Real.sqrt (N * (m * y))) / m := by
    rw [div_le_iff₀ hm']
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : Cf * I / m ≤ Cs * I / m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCf hI) hm'.le
  have h4 : 4 * p ≤ C * p := mul_le_mul_of_nonneg_right hC hp
  linarith

end SigmaModel.CalEntropyTransfer
