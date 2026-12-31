module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Summing scale energies in P2:L1394–1398. -/

public section

namespace SigmaModel.ReplaceFilling

private theorem sum_dyadic_linear (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 : ℝ)^i) ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

private theorem sum_dyadic_small (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ Finset.range k, if (2 : ℝ)^i ≤ t then (2 : ℝ)^i else 0) ≤ 2*t := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    by_cases h : (2:ℝ)^k ≤ t
    · calc
        _ ≤ ∑ i ∈ Finset.range (k+1), (2:ℝ)^i :=
          Finset.sum_le_sum (fun i _ => by split; exact le_rfl; positivity)
        _ ≤ 2^(k+1) := sum_dyadic_linear _
        _ ≤ _ := by rw [pow_succ]; linarith
    · rwa [Finset.sum_range_succ, ite_eq_right h, add_zero]

private theorem sum_dyadic_large (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ i ∈ Finset.range k, if t < (2 : ℝ)^i then (2:ℝ)⁻¹^i else 0) ≤
      2/t - 2*min (1/t) ((2:ℝ)⁻¹^k) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,pow_zero]
    have h := min_le_left (1/t) (1:ℝ)
    rw [show (2:ℝ)/t = 2*(1/t) by ring]
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0:ℝ) < 2^k := by positivity
    have hinv : (2:ℝ)⁻¹^k = 1/(2:ℝ)^k := by rw [inv_pow, one_div]
    have hinv' : (2:ℝ)⁻¹^(k+1) = (2:ℝ)⁻¹^k/2 := by rw [pow_succ]; ring
    rw [hinv']
    by_cases h : t < (2:ℝ)^k
    · have h₁ : (2:ℝ)⁻¹^k ≤ 1/t := by
        rw [hinv]
        exact one_div_le_one_div_of_le ht h.le
      have h₂ : (2:ℝ)⁻¹^k/2 ≤ 1/t := by
        have hp : 0 ≤ (2:ℝ)⁻¹^k := by positivity
        linarith
      rw [min_eq_right h₁] at ih
      rw [ite_eq_left h, min_eq_right h₂]
      linarith
    · rw [ite_eq_right h,add_zero]
      have hmono : min (1/t) ((2:ℝ)⁻¹^k/2) ≤ min (1/t) ((2:ℝ)⁻¹^k) := by
        apply min_le_min le_rfl
        have hp : 0 ≤ (2:ℝ)⁻¹^k := by positivity
        linarith
      linarith

/-- Uniform bound for the sum of the two alternative dyadic costs. -/
theorem sum_dyadic_cost (k : ℕ) {N S j : ℝ} (hN : 0 < N) (hS : 0 ≤ S)
    (hj : 2 ≤ j) (hNk : (2:ℝ)^k ≤ N) :
    (∑ i ∈ Finset.range (k+1), min ((2:ℝ)^i*S) (N*((2:ℝ)^i)^(1-j))) ≤
      4 * min (N*S) (N^(1/j)*S^(1-1/j)) := by
  have hj' : 0 < j := by linarith
  have hlinear :
      (∑ i ∈ Finset.range (k+1), min ((2:ℝ)^i*S) (N*((2:ℝ)^i)^(1-j))) ≤
        4*(N*S) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), (2:ℝ)^i*S :=
        Finset.sum_le_sum (fun i _ => min_le_left _ _)
      _ = (∑ i ∈ Finset.range (k+1), (2:ℝ)^i)*S := by rw [Finset.sum_mul]
      _ ≤ (2:ℝ)^(k+1)*S := mul_le_mul_of_nonneg_right (sum_dyadic_linear _) hS
      _ ≤ _ := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hNk hS,
          mul_nonneg hN.le hS]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine le_min hlinear ?_
  by_cases hzero : S = 0
  · subst S
    have hp : 1 - 1/j ≠ 0 := by
      have := (div_lt_one₀ hj').mpr (show (1:ℝ) < j by linarith)
      linarith
    rw [Real.zero_rpow hp, mul_zero, mul_zero]
    apply Finset.sum_nonpos
    intro i _
    simpa only [mul_zero] using (min_le_left (0:ℝ) (N*((2:ℝ)^i)^(1-j)))
  have hS' : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  let t := (N/S)^(1/j)
  have ht : 0 < t := by dsimp [t]; positivity
  have htj : t^j = N/S := by
    dsimp [t]
    rw [← Real.rpow_mul (div_nonneg hN.le hS)]
    rw [one_div_mul_cancel hj'.ne', Real.rpow_one]
  have htE : N*t^(1-j) = t*S := by
    have he : t^(1-j) = t/t^j := by
      rw [Real.rpow_sub ht, Real.rpow_one]
    rw [he,htj]
    field_simp
  have hts : t*S = N^(1/j)*S^(1-1/j) := by
    dsimp [t]
    rw [Real.div_rpow hN.le hS, Real.rpow_sub hS', Real.rpow_one]
    ring
  have hpoint (i : ℕ) :
      min ((2:ℝ)^i*S) (N*((2:ℝ)^i)^(1-j)) ≤
        (if (2:ℝ)^i ≤ t then (2:ℝ)^i else 0)*S +
        (if t < (2:ℝ)^i then (2:ℝ)⁻¹^i else 0)*(N*t^(2-j)) := by
    by_cases hi : (2:ℝ)^i ≤ t
    · rw [ite_eq_left hi,ite_eq_right (not_lt_of_ge hi),zero_mul,add_zero]
      exact min_le_left _ _
    · have hi' : t < (2:ℝ)^i := lt_of_not_ge hi
      have hp : (0:ℝ) < 2^i := by positivity
      rw [ite_eq_right hi,ite_eq_left hi',zero_mul,zero_add]
      refine (min_le_right _ _).trans ?_
      have he : ((2:ℝ)^i)^(1-j) = ((2:ℝ)^i)^(2-j) / (2:ℝ)^i := by
        rw [show 1-j = (2-j)-1 by ring, Real.rpow_sub hp,Real.rpow_one]
      rw [he,inv_pow]
      have h := Real.rpow_le_rpow_of_nonpos ht hi'.le (show 2-j ≤ 0 by linarith)
      have h' := mul_le_mul_of_nonneg_left h hN.le
      calc
        _ = (N*((2:ℝ)^i)^(2-j))/(2:ℝ)^i := by ring
        _ ≤ (N*t^(2-j))/(2:ℝ)^i := div_le_div_of_nonneg_right h' hp.le
        _ = _ := by rw [div_eq_mul_inv]; ring
  have hlarge := sum_dyadic_large (k+1) ht
  have hlarge' : (∑ i ∈ Finset.range (k+1),
      if t < (2:ℝ)^i then (2:ℝ)⁻¹^i else 0) ≤ 2/t := by
    have h : 0 ≤ min (1/t) ((2:ℝ)⁻¹^(k+1)) := by positivity
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ((if (2:ℝ)^i ≤ t then (2:ℝ)^i else 0)*S +
        (if t < (2:ℝ)^i then (2:ℝ)⁻¹^i else 0)*(N*t^(2-j))) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ ≤ (2*t)*S + (2/t)*(N*t^(2-j)) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (sum_dyadic_small _ ht.le) hS)
        (mul_le_mul_of_nonneg_right hlarge' (by positivity))
    _ = 4*(t*S) := by
      have he : t^(2-j)/t = t^(1-j) := by
        have h := Real.rpow_sub ht (2-j) 1
        rw [Real.rpow_one] at h
        rw [← h]
        congr 1
        ring
      calc
        _ = 2*(t*S)+2*N*(t^(2-j)/t) := by ring
        _ = _ := by rw [he, mul_assoc 2 N, htE]; ring
    _ = _ := by rw [hts]

end SigmaModel.ReplaceFilling
