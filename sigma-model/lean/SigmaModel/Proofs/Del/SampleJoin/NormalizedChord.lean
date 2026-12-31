module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chords under normalization of perturbed unit vectors

The estimate in P2:L4495–4507 applies to one bond of the interpolation toward
a smooth template in DelSampleJoin.
-/

public section

namespace SigmaModel.DelSampleJoin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_difference {a b d e : E} {η : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ ≤ η) (he : ‖e‖ ≤ η) :
    |‖a + d‖ ^ 2 - ‖b + e‖ ^ 2| ≤ 2 * η * ‖a - b‖ + (2 + 2 * η) * ‖d - e‖ := by
  have hinner :
      |inner ℝ a d - inner ℝ b e| ≤ η * ‖a - b‖ + ‖d - e‖ := by
    have hid : inner ℝ a d - inner ℝ b e = inner ℝ (a - b) d + inner ℝ b (d - e) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hid]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · calc
        _ ≤ ‖a - b‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖a - b‖ * η := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = η * ‖a - b‖ := mul_comm _ _
    · simpa [hb] using abs_real_inner_le_norm b (d - e)
  have hnorms : |‖d‖ ^ 2 - ‖e‖ ^ 2| ≤ 2 * η * ‖d - e‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hrev : |‖d‖ - ‖e‖| ≤ ‖d - e‖ := abs_norm_sub_norm_le _ _
    exact mul_le_mul (by linarith : ‖d‖ + ‖e‖ ≤ 2 * η) hrev
      (abs_nonneg _) (by linarith [norm_nonneg d])
  rw [norm_add_sq_real, norm_add_sq_real, ha, hb]
  have hid : (1 : ℝ) ^ 2 + 2 * inner ℝ a d + ‖d‖ ^ 2 -
      (1 ^ 2 + 2 * inner ℝ b e + ‖e‖ ^ 2) =
      2 * (inner ℝ a d - inner ℝ b e) + (‖d‖ ^ 2 - ‖e‖ ^ 2) := by ring
  rw [hid]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Changing two nearby unit vectors by small perturbations and renormalizing
changes their chord by a controlled multiple of the perturbation difference,
plus a term proportional to the original chord. -/
theorem normalize_perturbation_sub_le {a b d e : E} {η : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ ≤ η) (he : ‖e‖ ≤ η) (hη : η ≤ 1 / 2) :
    let N (x : E) := ‖x‖⁻¹ • x
    ‖(N (a + d) - a) - (N (b + e) - b)‖ ≤ 20 * (‖d - e‖ + η * ‖a - b‖) := by
  let A := ‖a + d‖
  let B := ‖b + e‖
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hd
  have hA : |A - 1| ≤ η := by
    have h := abs_norm_sub_norm_le (a + d) a
    simpa [A, ha, hd] using h.trans (show ‖a + d - a‖ ≤ η by simpa using hd)
  have hB : |B - 1| ≤ η := by
    have h := abs_norm_sub_norm_le (b + e) b
    simpa [B, hb, he] using h.trans (show ‖b + e - b‖ ≤ η by simpa using he)
  have hA₁ : 1 / 2 ≤ A := by linarith [(abs_le.mp hA).1]
  have hB₁ : 1 / 2 ≤ B := by linarith [(abs_le.mp hB).1]
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  have hAinv : A⁻¹ ≤ 2 := (inv_le_comm₀ hA₀ (by norm_num)).mpr (by linarith)
  have hAinv' : |A⁻¹ - 1| ≤ 2 * η := by
    rw [show A⁻¹ - 1 = (1 - A) / A by field_simp, abs_div, abs_sub_comm 1 A,
      abs_of_pos hA₀, div_eq_mul_inv]
    exact (mul_le_mul hA hAinv (inv_nonneg.mpr hA₀.le) hη₀).trans_eq (mul_comm _ _)
  have hdiff : |A - B| ≤ 2 * η * ‖a - b‖ + 3 * ‖d - e‖ := by
    have h := norm_sq_difference ha hb hd he
    change |A ^ 2 - B ^ 2| ≤ _ at h
    rw [sq_sub_sq, abs_mul, abs_of_pos (by positivity : 0 < A + B)] at h
    have hAB : 1 ≤ A + B := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hAB (abs_nonneg (A - B)),
      mul_le_mul_of_nonneg_right (show 2 + 2 * η ≤ 3 by linarith) (norm_nonneg (d - e))]
  have hmod : |A⁻¹ - B⁻¹| * B ≤ 2 * |A - B| := by
    rw [show A⁻¹ - B⁻¹ = (B - A) / (A * B) by field_simp, abs_div, abs_sub_comm B A,
      abs_of_pos (mul_pos hA₀ hB₀)]
    rw [show |A - B| / (A * B) * B = |A - B| * A⁻¹ by field_simp]
    rw [mul_comm 2 |A - B|]
    exact mul_le_mul_of_nonneg_left hAinv (abs_nonneg _)
  change ‖(A⁻¹ • (a + d) - a) - (B⁻¹ • (b + e) - b)‖ ≤ _
  have hid : (A⁻¹ • (a + d) - a) - (B⁻¹ • (b + e) - b) =
      A⁻¹ • (d - e) + (A⁻¹ - 1) • (a - b) + (A⁻¹ - B⁻¹) • (b + e) := by
    simp only [smul_add, smul_sub, sub_smul, one_smul]
    abel
  rw [hid]
  refine ((norm_add_le (A⁻¹ • (d - e) + (A⁻¹ - 1) • (a - b)) _).trans
    (add_le_add (norm_add_le (A⁻¹ • (d - e)) ((A⁻¹ - 1) • (a - b))) le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA₀)]
  change A⁻¹ * ‖d - e‖ + |A⁻¹ - 1| * ‖a - b‖ + |A⁻¹ - B⁻¹| * B ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hAinv (norm_nonneg (d - e)),
    mul_le_mul_of_nonneg_right hAinv' (norm_nonneg (a - b)),
    mul_nonneg hη₀ (norm_nonneg (a - b)), norm_nonneg (d - e)]

end SigmaModel.DelSampleJoin


