module

public import SigmaModel.Proofs.Screen.SeparatedDual.LogTelescope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The scalar aggregation of the rotation-score tensor estimates, L5945–L5969. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenPairScore

private theorem geometric_sum_le_two {L : ℕ} (hL : 2 ≤ L) (j : ℕ) :
    ∑ m ∈ Finset.range (j + 1), ((L : ℝ) ^ m)⁻¹ ≤ 2 := by
  have hl : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlpos : 0 < L := by omega
  calc
    _ ≤ ∑ m ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro m _
      rw [← inv_pow]
      have hp : (0 : ℝ) < L := by exact_mod_cast hlpos
      exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (by
        simpa only [one_div] using (inv_le_inv₀ hp (by norm_num)).2 hl) _
    _ ≤ _ := by
      have hs := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
      have h := hs.sum_le_tsum (Finset.range (j + 1)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      norm_num at h ⊢
      exact h

/-- Weighted Cauchy–Schwarz for a finite collection of nonnegative products. -/
theorem weighted_sqrt_sq {I : Type*} (S : Finset I) (w a : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, w i * √(a i)) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * a i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
    (fun i hi => mul_nonneg (hw i hi) (ha i hi))
  intro i hi
  rw [mul_pow, Real.sq_sqrt (ha i hi)]
  ring_nf
  rfl

/-- The squared tensor budget is bounded by a weighted sum of the scale products
and the squared microscopic remainder. -/
theorem tensor_square_bound {L j : ℕ} (hL : 2 ≤ L)
    (a : ℕ → ℝ) (ha : ∀ m ≤ j, 0 ≤ a m) (b : ℝ) :
    (2 * (1 + (L : ℝ)) * ∑ m ∈ Finset.range (j + 1), ((L : ℝ) ^ m)⁻¹ * √(a m) +
      ((L : ℝ) ^ j)⁻¹ * b) ^ 2 ≤
    16 * (1 + (L : ℝ)) ^ 2 * (∑ m ∈ Finset.range (j + 1), ((L : ℝ) ^ m)⁻¹ * a m) +
      2 * ((L : ℝ) ^ j)⁻¹ * b ^ 2 := by
  let w (m : ℕ) := ((L : ℝ) ^ m)⁻¹
  let S := Finset.range (j + 1)
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  have ha' (m : ℕ) (hm : m ∈ S) : 0 ≤ a m := ha m (by simpa [S] using hm)
  have hsum : 0 ≤ ∑ m ∈ S, w m * a m :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hw m) (ha' m hm)
  have hcs := (weighted_sqrt_sq S w a (fun m _ => hw m) ha').trans
    (mul_le_mul_of_nonneg_right (geometric_sum_le_two hL j) hsum)
  have hj : w j ≤ 1 := by
    dsimp [w]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)))
  have hj' : w j ^ 2 ≤ w j := by nlinarith only [mul_nonneg (hw j) (sub_nonneg.mpr hj)]
  change (2 * (1 + (L : ℝ)) * ∑ m ∈ S, w m * √(a m) + w j * b)^2 ≤
    16 * (1 + (L : ℝ)) ^ 2 * (∑ m ∈ S, w m * a m) + 2 * w j * b^2
  have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (2 * (1 + (L : ℝ))))
  have h2 := mul_le_mul_of_nonneg_right hj' (sq_nonneg b)
  nlinarith only [h1, h2, sq_nonneg
    (2 * (1 + (L : ℝ)) * (∑ m ∈ S, w m * √(a m)) - w j * b)]

end SigmaModel.ScreenPairScore
