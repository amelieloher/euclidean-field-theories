module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Proofs.S1011.Qdiff.Recurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale comparisons for the iteration in Lemma 11.6, lines 3668–3670. -/

namespace Phi44.Proofs

/-- Decreasing the positive power worsens the decay bound, uniformly in
the level. -/
public theorem qdiff_decay_mono {b : ℕ} [NeZero b] {c c' : ℝ} (hc : c ≤ c') (j : ℕ) :
    ((b : ℝ) ^ j) ^ (-c') ≤ ((b : ℝ) ^ j) ^ (-c) := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) (neg_le_neg hc)

/-- The decay cost between level (j) and a later level (i) is at most
((3/2)^{i-j}) when the exponent is chosen as in line 3668. -/
public theorem qdiff_decay_shift {b : ℕ} [NeZero b] {c : ℝ}
    (hc : (b : ℝ) ^ c ≤ 3 / 2) {j i : ℕ} (hj : j ≤ i) :
    ((b : ℝ) ^ j) ^ (-c) ≤ ((b : ℝ) ^ i) ^ (-c) * (3 / 2 : ℝ) ^ (i - j) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he : ((b : ℝ) ^ j) ^ (-c) =
      ((b : ℝ) ^ i) ^ (-c) * ((b : ℝ) ^ c) ^ (i - j) := by
    rw [← Real.rpow_natCast_mul hb.le, ← Real.rpow_natCast_mul hb.le,
      ← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
    congr 1
    rw [Nat.cast_sub hj]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hb.le _) hc _) (by positivity)

/-- The reciprocal scale compares (g_j) to (g_i) with one factor
(1+i-j) as in Theorem 8.15 and paper line 3668. -/
public theorem qdiff_coupling_shift {g c C x y : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (hc : 0 < c) (hC : 0 ≤ C)
    {j i : ℕ} (hj : j ≤ i)
    (hx : x ≤ C / (g⁻¹ + j)) (hy : c / (g⁻¹ + i) ≤ y) :
    x ≤ (C / c) * (1 + (i - j : ℕ)) * y := by
  have hgi : 0 < g⁻¹ + (i : ℝ) := by positivity
  have hgj : 0 < g⁻¹ + (j : ℝ) := by positivity
  have hg' : 1 ≤ g⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hg).mpr (by simpa only [one_mul] using hg₁)
  have hdiff : g⁻¹ + (i : ℝ) ≤ (1 + (↑(i - j) : ℝ)) * (g⁻¹ + j) := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ g⁻¹ + (j : ℝ) by linarith) (Nat.cast_nonneg (i - j))
    rw [Nat.cast_sub hj] at hh ⊢
    nlinarith only [hh]
  calc
    _ ≤ C / (g⁻¹ + j) := hx
    _ ≤ C * (1 + (↑(i - j) : ℝ)) / (g⁻¹ + i) := by
      apply (div_le_div_iff₀ hgj hgi).mpr
      exact (mul_le_mul_of_nonneg_left hdiff hC).trans_eq (by ring)
    _ = (C / c) * (1 + (↑(i - j) : ℝ)) * (c / (g⁻¹ + i)) := by
      field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

end Phi44.Proofs
