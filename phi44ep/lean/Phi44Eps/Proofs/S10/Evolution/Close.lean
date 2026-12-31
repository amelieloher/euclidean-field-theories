module

public import Phi44Eps.Proofs.S10.Evolution.Kernel
public import Phi44Eps.Proofs.S10.Evolution.Jets
public import Phi44Eps.Proofs.S10.Evolution.Numbers
import Phi44Eps.Proofs.S10.Calculus.Weights
import Mathlib.Tactic.Linarith

/-!
# Bounds for the products of the weights (paper, proof of Lemma 10.6 (iii), lines 3626–3645)

After the localisation, the product of the weights of the test functions near the points `b_i` is at most `C u^s` times `dilationKernel`: `prod_zero_le` for `s = 0`; `prod_one_le` in `CloseOne.lean` for
`s = 1`, and `prod_two_le` in `TaylorWeight.lean` for `s = 2`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

public theorem diam_le_of_close {u : ℝ} (hu : 0 ≤ u) {j : Fin m} {b a : Fin m → Space} (h : Close u j b a) : 1 + configDiam a ≤ 9 + u * configDiam b := by
  have h0 : 0 ≤ u * configDiam b := mul_nonneg hu (configDiam_nonneg b)
  have h1 (i : Fin m) : ∃ k, ‖u • b k - a i‖ ≤ 4 := (h i).elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩
  have h2 : configDiam a ≤ 8 + u * configDiam b := by
    refine configDiam_le (by linarith only [h0]) fun i k => ?_
    obtain ⟨i', hi⟩ := h1 i
    obtain ⟨k', hk⟩ := h1 k
    have h3 : ‖u • b i' - u • b k'‖ ≤ u * configDiam b := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (dist_le_configDiam b i' k') hu
    have h4 := norm_sub_le_norm_sub_add_norm_sub (a i) (u • b i') (a k)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (u • b i') (u • b k') (a k)
    rw [norm_sub_rev (a i) (u • b i')] at h4
    linarith only [h3, h4, h5, hi, hk]
  linarith only [h2]

/-- A bound by the quotient of the weights is a bound by the kernel. -/
public theorem ofReal_le_kernel {u : ℝ} {j : Fin m} {b a : Fin m → Space} (h : Close u j b a) {x C : ℝ} (hC : 0 < C)
    (hx : x * (1 + configDiam a) ^ 400 ≤ C * (1 + configDiam b) ^ 400) : ENNReal.ofReal x ≤ ENNReal.ofReal C * dilationKernel u j b a := by
  have h1 : ENNReal.ofReal (x / C) ≤ dilationKernel u j b a := by
    refine le_dilationKernel h ?_
    have h0 : 0 ≤ (1 + configDiam a) ^ 400 := pow_nonneg (add_nonneg zero_le_one (configDiam_nonneg a)) _
    rw [weight_eq, weight_eq, ← ENNReal.ofReal_mul' h0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hC).2 (hx.trans_eq (mul_comm _ _))
  calc ENNReal.ofReal x = ENNReal.ofReal C * ENNReal.ofReal (x / C) := by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']
    _ ≤ _ := mul_le_mul_right h1 _

/-- The weights for `s = 0`. -/
public theorem prod_zero_le {u P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hP : 0 < P) (j : Fin m) (b a : Fin m → Space) :
    ∏ i, ENNReal.ofReal (4 * (9 * flag (‖u • b i - a i‖ ≤ 2)) * P) ≤ ENNReal.ofReal ((36 * P) ^ m * cap) * dilationKernel u j b a := by
  by_cases h : ∀ i, ‖u • b i - a i‖ ≤ 2
  · have h1 (i : Fin m) : ENNReal.ofReal (4 * (9 * flag (‖u • b i - a i‖ ≤ 2)) * P) = ENNReal.ofReal (36 * P) := by rw [flag_pos (h i)]; congr 1; ring
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
    have hc : Close u j b a := fun i => Or.inl ((h i).trans (by norm_num))
    have hcap := cap_pos
    refine ofReal_le_kernel hc (by positivity) ?_
    have h2 : 1 + configDiam a ≤ 9 * (1 + configDiam b) := by
      have := diam_le_of_close hu hc
      have h3 := mul_le_mul_of_nonneg_right hu1 (configDiam_nonneg b)
      linarith only [this, h3, configDiam_nonneg b]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap_zero (by linarith only [configDiam_nonneg a]) h2 (by linarith only [configDiam_nonneg b])) (by positivity)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [flag_neg hi.not_ge]; simp)]
    exact zero_le

public theorem scale_dist {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) {x c : Space} (h : ‖x - c‖ ≤ 2) : ‖u • x - u • c‖ ≤ 2 := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans h

public theorem dist_centre {b : Fin m → Space} {j : Fin m} {c : Space} (h : ‖b j - c‖ ≤ 2) (i : Fin m) : 1 + ‖b i - c‖ ≤ 3 * (1 + configDiam b) := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub (b i) (b j) c, h, dist_le_configDiam b i j, configDiam_nonneg b]

end Phi44Eps.Proofs.KernelEvolution
