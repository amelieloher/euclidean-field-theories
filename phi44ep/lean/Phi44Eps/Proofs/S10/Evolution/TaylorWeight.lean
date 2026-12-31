module

public import Phi44Eps.Proofs.S10.Evolution.Kernel
public import Phi44Eps.Proofs.S10.Evolution.Jets
public import Phi44Eps.Proofs.S10.Evolution.Numbers
import Phi44Eps.Proofs.S10.Evolution.Close
import Mathlib.Tactic.Linarith

/-!
# The product of the weights for two points and a vanishing first moment (paper, lines 3639–3647)

`prod_two_le` bounds the product of the weights of the localised tests for `s = 2`. If `t = u (1 + |b₂ - c|) > 1`, the test and its Taylor polynomial are estimated separately, as in the paper: the
polynomial is of size `t`, but it forces `a₂` to be near `a₁`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

private theorem diam_two_le {a : Fin 2 → Space} {r : ℝ} (h : ‖a 0 - a 1‖ ≤ r) : configDiam a ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  refine configDiam_le hr fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa using hr
  · exact h
  · rw [norm_sub_rev]; exact h
  · simpa using hr

section

variable {u : ℝ} {b a : Fin 2 → Space} {c : Space}

private theorem close_two (hu : 0 ≤ u) (hu1 : u ≤ 1) (h0 : ‖u • b 0 - a 0‖ ≤ 2) (hb : ‖b 0 - c‖ ≤ 2) (h : ‖u • b 1 - a 1‖ ≤ 2 ∨ ‖u • c - a 1‖ ≤ 1) : Close u 0 b a := by
  have hcb := scale_dist hu hu1 hb
  rw [Close, Fin.forall_fin_two]
  refine ⟨Or.inl (h0.trans (by norm_num)), h.elim (fun h => Or.inl (h.trans (by norm_num))) fun h => Or.inr ?_⟩
  linarith only [norm_sub_le_norm_sub_add_norm_sub (u • b 0) (u • c) (a 1), hcb, h]

/-- The bound with the two weights as variables `A`, `B`. -/
private theorem taylor_weight_aux (hu : 0 ≤ u) (hu1 : u ≤ 1) (h0 : ‖u • b 0 - a 0‖ ≤ 2) (hb : ‖b 0 - c‖ ≤ 2) {A B : ℝ} (hX : 0 ≤ cap * u ^ 2 * B)
    (hsmall : 1 + configDiam a ≤ 11 → (u * (1 + ‖b 1 - c‖)) ^ 2 * A ≤ 9 * cap * u ^ 2 * B)
    (hlinear : 1 + configDiam a ≤ 11 → 1 < u * (1 + ‖b 1 - c‖) → u * (1 + ‖b 1 - c‖) * A ≤ 9 * cap * u ^ 2 * B)
    (hlarge : 1 + configDiam a ≤ 9 * (1 + u * (1 + configDiam b)) → 1 < u * (1 + ‖b 1 - c‖) → A ≤ cap * u ^ 2 * B) :
    taylorBound u (a 1) (b 1) c * A ≤ 99 * cap * u ^ 2 * B := by
  have hcb := scale_dist hu hu1 hb
  rcases le_or_gt (u * (1 + ‖b 1 - c‖)) 1 with ht | ht
  · rw [taylorBound_of_le ht]
    by_cases h : ‖u • b 1 - a 1‖ ≤ 2 ∨ ‖u • c - a 1‖ ≤ 1
    · rw [flag_pos h, mul_one]
      have h1 : configDiam b ≤ 2 + ‖b 1 - c‖ := by
        refine diam_two_le ((norm_sub_le_norm_sub_add_norm_sub (b 0) c (b 1)).trans ?_)
        rw [norm_sub_rev c]
        linarith only [hb]
      have h2 : 1 + configDiam a ≤ 11 := by
        have h3 := diam_le_of_close hu (close_two hu hu1 h0 hb h)
        have h4 := mul_le_mul_of_nonneg_left h1 hu
        linarith only [h3, h4, ht, hu1]
      have h5 := hsmall h2
      linarith only [h5, hX]
    · rw [flag_neg h, mul_zero, zero_mul]
      linarith only [hX]
  · rw [taylorBound_of_lt ht, add_mul]
    have h1 : 9 * flag (‖u • b 1 - a 1‖ ≤ 2) * A ≤ 9 * (cap * u ^ 2 * B) := by
      by_cases h : ‖u • b 1 - a 1‖ ≤ 2
      · rw [flag_pos h, mul_one]
        have h2 : 1 + configDiam a ≤ 9 * (1 + u * (1 + configDiam b)) := by
          have h3 := diam_le_of_close hu (close_two hu hu1 h0 hb (Or.inl h))
          have h4 := mul_nonneg hu (configDiam_nonneg b)
          linarith only [h3, h4, hu]
        exact mul_le_mul_of_nonneg_left (hlarge h2 ht) (by norm_num)
      · rw [flag_neg h, mul_zero, zero_mul]
        linarith only [hX]
    have h2 : 10 * (u * (1 + ‖b 1 - c‖)) * flag (‖u • c - a 1‖ ≤ 1) * A ≤ 90 * (cap * u ^ 2 * B) := by
      by_cases h : ‖u • c - a 1‖ ≤ 1
      · rw [flag_pos h, mul_one]
        have h3 : 1 + configDiam a ≤ 11 := by
          have h4 : configDiam a ≤ 5 := by
            refine diam_two_le ?_
            have h5 := norm_sub_le_norm_sub_add_norm_sub (a 0) (u • b 0) (a 1)
            have h6 := norm_sub_le_norm_sub_add_norm_sub (u • b 0) (u • c) (a 1)
            rw [norm_sub_rev (a 0) (u • b 0)] at h5
            linarith only [h5, h6, h0, hcb, h]
          linarith only [h4]
        have h7 := hlinear h3 ht
        linarith only [h7]
      · rw [flag_neg h, mul_zero, zero_mul]
        linarith only [hX]
    linarith only [h1, h2]

private theorem taylor_weight (hu : 0 ≤ u) (hu1 : u ≤ 1) (h0 : ‖u • b 0 - a 0‖ ≤ 2) (hb : ‖b 0 - c‖ ≤ 2) :
    taylorBound u (a 1) (b 1) c * (1 + configDiam a) ^ 400 ≤ 99 * cap * u ^ 2 * (1 + configDiam b) ^ 400 := by
  have hD : 1 ≤ 1 + configDiam b := le_add_of_nonneg_right (configDiam_nonneg b)
  have hA : 0 ≤ 1 + configDiam a := add_nonneg zero_le_one (configDiam_nonneg a)
  have ht3 : u * (1 + ‖b 1 - c‖) ≤ 3 * (u * (1 + configDiam b)) := by
    have := mul_le_mul_of_nonneg_left (dist_centre hb 1) hu
    linarith only [this]
  have ht0 : 0 ≤ u * (1 + ‖b 1 - c‖) := by positivity
  exact taylor_weight_aux hu hu1 h0 hb (mul_nonneg (mul_nonneg cap_pos.le (sq_nonneg u)) (pow_nonneg (zero_le_one.trans hD) _))
    (fun h => cap_two_small hD hA h ht0 ht3) (fun h ht => cap_two_linear hD hA h ht ht3) fun h ht => cap_two_large hu hu1 hD hA h ht ht3

private theorem taylor_close (hu : 0 ≤ u) (hu1 : u ≤ 1) (h0 : ‖u • b 0 - a 0‖ ≤ 2) (hb : ‖b 0 - c‖ ≤ 2) (h : taylorBound u (a 1) (b 1) c ≠ 0) : Close u 0 b a := by
  refine close_two hu hu1 h0 hb ?_
  by_contra hc
  refine h ?_
  rcases le_or_gt (u * (1 + ‖b 1 - c‖)) 1 with ht | ht
  · rw [taylorBound_of_le ht, flag_neg hc, mul_zero]
  · rw [taylorBound_of_lt ht, flag_neg fun h => hc (Or.inl h), flag_neg fun h => hc (Or.inr h), mul_zero, mul_zero, add_zero]

end

/-- The weights for `s = 2`. -/
public theorem prod_two_le {u P : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hP : 0 < P) (b a : Fin 2 → Space) (c : Space) :
    ENNReal.ofReal (4 * (4 * (9 * flag (‖u • b 0 - a 0‖ ≤ 2)) * (P * flag (‖b 0 - c‖ ≤ 2))) * P) * ENNReal.ofReal (4 * taylorBound u (a 1) (b 1) c * P) ≤
      ENNReal.ofReal (flag (‖b 0 - c‖ ≤ 2)) * (ENNReal.ofReal (4 * P * (36 * P) * (4 * P) * (99 * cap) * u ^ 2) * dilationKernel u 0 b a) := by
  by_cases hb : ‖b 0 - c‖ ≤ 2
  swap
  · rw [flag_neg hb]
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, le_refl]
  by_cases h0 : ‖u • b 0 - a 0‖ ≤ 2
  swap
  · rw [flag_neg h0]
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  by_cases hT : taylorBound u (a 1) (b 1) c = 0
  · rw [hT]
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  have hcap := cap_pos
  rw [flag_pos hb, flag_pos h0, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)]
  refine ofReal_le_kernel (taylor_close hu.le hu1 h0 hb hT) (by positivity) ?_
  have h1 := mul_le_mul_of_nonneg_left (taylor_weight hu.le hu1 h0 hb) (by positivity : 0 ≤ 4 * P * (36 * P) * (4 * P))
  have h2 : 4 * (4 * (9 * 1) * (P * 1)) * P * (4 * taylorBound u (a 1) (b 1) c * P) = 4 * P * (36 * P) * (4 * P) * taylorBound u (a 1) (b 1) c := by ring
  rw [h2, mul_assoc]
  refine h1.trans_eq ?_
  simp only [mul_assoc]

end Phi44Eps.Proofs.KernelEvolution
