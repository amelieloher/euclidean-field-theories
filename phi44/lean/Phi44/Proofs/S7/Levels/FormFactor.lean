module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real block form factors for consecutive levels

On the fine reciprocal cube, the factor in paper line 596 is the continuum sinc
times the reciprocal of a sinc at the fine momentum. The latter is uniformly
bounded and differs from one quadratically, as used in lines 753–755 and 767.
-/

public section

namespace Phi44.Proofs

theorem levels_aliasFactor_periodic {s : ℕ} (hs : Odd s) :
    Function.Periodic (aliasFactor s) (2 * Real.pi) := by
  intro p
  have hn : (p + 2 * Real.pi) / 2 = p / 2 + Real.pi := by ring
  have hd : (s : ℝ) * (p + 2 * Real.pi) / 2 = (s : ℝ) * p / 2 + s * Real.pi := by ring
  have hs' : (-1 : ℝ) ^ s = -1 := hs.neg_one_pow
  rw [aliasFactor, aliasFactor, hn, hd, Real.sin_add_pi, Real.cos_add_pi,
    Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, hs']
  simp only [neg_eq_zero, neg_one_mul, div_neg, neg_div, mul_neg, neg_neg]

private theorem levels_sinc_lower {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    1 / 2 ≤ Real.sinc x := by
  by_cases h : x = 0
  · simp [h]
    norm_num
  have hpos : 0 < Real.sinc x := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · rw [← Real.sinc_neg x, Real.sinc_of_ne_zero (neg_ne_zero.mpr h)]
      have hx' : -x < Real.pi := by linarith only [(abs_le.mp hx).1, Real.pi_pos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) hx') (neg_pos.mpr hneg)
    · rw [Real.sinc_of_ne_zero h]
      have hx' : x < Real.pi := by linarith only [(abs_le.mp hx).2, Real.pi_pos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hx') hpos
  have hcompare := Real.mul_abs_le_abs_sin hx
  have he : |Real.sin x| = Real.sinc x * |x| := by
    rw [← abs_of_pos hpos, ← abs_mul, Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  rw [he, mul_le_mul_iff_left₀ (abs_pos.mpr h)] at hcompare
  exact ((le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])).trans hcompare

private theorem levels_sinc_sub_one (x : ℝ) :
    |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h, div_sub_one h, abs_div, abs_sub_comm]
  apply (div_le_iff₀ (abs_pos.mpr h)).mpr
  calc
    _ ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
    _ = _ := by rw [← sq_abs x]; ring

/-- Uniform bound and small-momentum error of the sinc correction to the block factor. -/
theorem levels_sinc_reciprocal {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    1 ≤ (Real.sinc x)⁻¹ ∧ (Real.sinc x)⁻¹ ≤ 2 ∧ |(Real.sinc x)⁻¹ - 1| ≤ x ^ 2 / 3 := by
  have hhalf := levels_sinc_lower hx
  have hpos : 0 < Real.sinc x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf
  refine ⟨one_le_inv₀ hpos |>.mpr (Real.sinc_le_one x), inv_le_comm₀ hpos (by norm_num) |>.mpr ?_, ?_⟩
  · simpa only [one_div] using hhalf
  rw [show (Real.sinc x)⁻¹ - 1 = (1 - Real.sinc x) / Real.sinc x by field_simp [hpos.ne'],
    abs_div, abs_of_pos hpos, abs_sub_comm]
  calc
    _ ≤ (x ^ 2 / 6) / Real.sinc x :=
      div_le_div_of_nonneg_right (levels_sinc_sub_one x) hpos.le
    _ ≤ (x ^ 2 / 6) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
    _ = _ := by ring

/-- On the centered cube the factor equals sinc times its lattice correction, including
the removable value at zero. -/
theorem levels_aliasFactor_sinc {s : ℕ} [NeZero s] (r : ℝ) (hr : |r / (s : ℝ)| ≤ Real.pi) :
    aliasFactor s (r / (s : ℝ)) = Real.sinc (r / 2) * (Real.sinc (r / (s : ℝ) / 2))⁻¹ := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  by_cases h : r = 0
  · simp [h, aliasFactor]
  have hr₀ : r / (s : ℝ) / 2 ≠ 0 := div_ne_zero (div_ne_zero h hs) (by norm_num)
  have hsin : Real.sin (r / (s : ℝ) / 2) ≠ 0 := by
    have hhalf : |r / (s : ℝ) / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hr (by norm_num)
    have hpos := levels_sinc_lower hhalf
    rw [Real.sinc_of_ne_zero hr₀] at hpos
    exact fun hz => by rw [hz, zero_div] at hpos; norm_num at hpos
  rw [aliasFactor, ite_eq_right hsin, show (s : ℝ) * (r / (s : ℝ)) / 2 = r / 2 by
    field_simp [hs], Real.sinc_of_ne_zero (div_ne_zero h (by norm_num)),
    Real.sinc_of_ne_zero hr₀]
  field_simp [h, hs, hsin]

end Phi44.Proofs
