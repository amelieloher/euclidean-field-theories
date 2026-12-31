module

public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The Taylor polynomials in the centred readout integrals,
Step 2 of the proof of Lemma 6.10. -/

open Finset MvPolynomial
open scoped BigOperators

namespace KPZ.CovarianceExpansion

/-- Coefficient of the power of (1-z) with exponent (i+1) in (log z). -/
@[expose] public noncomputable def logCoefficient (i : ℕ) : ℝ := -(i + 1 : ℝ)⁻¹

/-- The terms of total degree at most (n) in the product of two logarithms. -/
@[expose] public def logPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n).product (range n)).filter fun ij => ij.1 + 1 + (ij.2 + 1) ≤ n

/-- The centred test polynomial for a single logarithm. -/
@[expose] public noncomputable def logPolynomial (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ range n, C (logCoefficient i) * (1 - X 0) ^ (i + 1)

/-- The centred test polynomial for a product of two logarithms. -/
@[expose] public noncomputable def logProductPolynomial (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ ij ∈ logPairs n,
    C (logCoefficient ij.1 * logCoefficient ij.2) *
      ((1 - X 0) ^ (ij.1 + 1) * (1 - X 1) ^ (ij.2 + 1))

private theorem totalDegree_one_sub_X (i : Fin 2) :
    (1 - X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  have h : -(X i : MvPolynomial (Fin 2) ℝ) = C (-1) * X i := by simp
  rw [h]
  exact (totalDegree_add _ _).trans (by
    simp only [totalDegree_one, zero_le, max_eq_right]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add]))

public theorem logPolynomial_degree (n : ℕ) : (logPolynomial n).totalDegree ≤ n := by
  unfold logPolynomial
  refine totalDegree_finsetSum_le ?_
  intro i hi
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (totalDegree_one_sub_X 0)).trans
      (by simpa only [mul_one] using Nat.succ_le_of_lt (mem_range.mp hi)))

public theorem logProductPolynomial_degree (n : ℕ) : (logProductPolynomial n).totalDegree ≤ n := by
  unfold logProductPolynomial
  refine totalDegree_finsetSum_le ?_
  intro ij hij
  have hn := (mem_filter.mp hij).2
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_)
  exact (Nat.add_le_add
    (by simpa only [mul_one] using Nat.mul_le_mul_left (ij.1 + 1) (totalDegree_one_sub_X 0))
    (by simpa only [mul_one] using Nat.mul_le_mul_left (ij.2 + 1) (totalDegree_one_sub_X 1))).trans hn

private noncomputable def logSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, logCoefficient i * (1 - x) ^ (i + 1)

private theorem abs_logCoefficient (i : ℕ) : |logCoefficient i| ≤ 1 := by
  rw [logCoefficient, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (i : ℝ) + 1))]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg i))

private theorem logSum_error (n : ℕ) {x ρ : ℝ}
    (hx : |1 - x| ≤ ρ) (hr : ρ ≤ 1 / 2) :
    |Real.log x - logSum n x| ≤ 2 * ρ ^ (n + 1) := by
  have hρ := (abs_nonneg _).trans hx
  have H := Real.abs_log_sub_add_sum_range_le (x := 1 - x) (by linarith) n
  have he : logSum n x = -(∑ i ∈ range n, (1 - x) ^ (i + 1) / (i + 1)) := by
    rw [logSum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold logCoefficient
    ring
  rw [sub_sub_cancel] at H
  rw [he, sub_neg_eq_add, add_comm]
  apply H.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - |1 - x|)]
  calc
    |1 - x| ^ (n + 1) ≤ ρ ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ ≤ 2 * ρ ^ (n + 1) * (1 - |1 - x|) := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |1 - x|) by linarith)
        (pow_nonneg hρ (n + 1))
      linarith only [hh]

private theorem abs_logSum (n : ℕ) {x ρ : ℝ} (hx : |1 - x| ≤ ρ) (hr : ρ ≤ 1) :
    |logSum n x| ≤ (n : ℝ) * ρ := by
  have hρ := (abs_nonneg _).trans hx
  unfold logSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, ρ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_pow]
      refine (mul_le_mul (abs_logCoefficient i) (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (pow_nonneg (abs_nonneg _) _) zero_le_one).trans ?_
      simpa only [one_mul, pow_one] using
        pow_le_pow_of_le_one hρ hr (Nat.succ_le_succ (Nat.zero_le i))
    _ = _ := by simp

private theorem abs_log_le (n : ℕ) {x ρ : ℝ} (hx : |1 - x| ≤ ρ) (hr : ρ ≤ 1 / 2) :
    |Real.log x| ≤ ((n : ℝ) + 2) * ρ := by
  have hρ := (abs_nonneg _).trans hx
  have hpow : ρ ^ (n + 1) ≤ ρ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hρ (by linarith : ρ ≤ 1)
      (Nat.succ_le_succ (Nat.zero_le n))
  calc
    _ = |(Real.log x - logSum n x) + logSum n x| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((n : ℝ) + 2) * ρ := by
      rw [add_mul, add_comm ((n : ℝ) * ρ)]
      exact add_le_add ((logSum_error n hx hr).trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
        (abs_logSum n hx (by linarith))

private theorem abs_logProduct_tail (n : ℕ) {x y ρ : ℝ}
    (hx : |1 - x| ≤ ρ) (hy : |1 - y| ≤ ρ) (hr : ρ ≤ 1 / 2) :
    |logSum n x * logSum n y -
        ∑ ij ∈ logPairs n, (logCoefficient ij.1 * logCoefficient ij.2) *
          ((1 - x) ^ (ij.1 + 1) * (1 - y) ^ (ij.2 + 1))| ≤
      (n : ℝ) ^ 2 * ρ ^ (n + 1) := by
  have hρ := (abs_nonneg _).trans hx
  let S := (range n).product (range n)
  let p (ij : ℕ × ℕ) := ij.1 + 1 + (ij.2 + 1) ≤ n
  let f (ij : ℕ × ℕ) := (logCoefficient ij.1 * logCoefficient ij.2) *
    ((1 - x) ^ (ij.1 + 1) * (1 - y) ^ (ij.2 + 1))
  have he : logSum n x * logSum n y = ∑ ij ∈ S, f ij := by
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range n, f (i, j) := by
        simp only [logSum, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        dsimp only [f]
        ring
      _ = _ := (sum_product (range n) (range n) f).symm
  change |logSum n x * logSum n y - ∑ ij ∈ S.filter p, f ij| ≤ _
  rw [he, ← sum_filter_add_sum_filter_not S p, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S.filter (fun ij => ¬p ij), ρ ^ (n + 1) := by
      apply sum_le_sum
      intro ij hij
      have hdeg : n + 1 ≤ ij.1 + 1 + (ij.2 + 1) :=
        Nat.succ_le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hij).2)
      dsimp only [f]
      simp only [abs_mul, abs_pow]
      refine (mul_le_mul ((mul_le_mul (abs_logCoefficient _) (abs_logCoefficient _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
          (pow_le_pow_left₀ (abs_nonneg _) hy _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hρ _))
          (by positivity) zero_le_one).trans ?_
      rw [one_mul, ← pow_add]
      exact pow_le_pow_of_le_one hρ (by linarith) hdeg
    _ ≤ (n : ℝ) ^ 2 * ρ ^ (n + 1) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
      exact_mod_cast (card_filter_le S _).trans_eq (by simp [S, pow_two])

public theorem logProductPolynomial_error (n : ℕ) (z : Fin 2 → ℝ)
    (hz : ‖z - 1‖ ≤ 1 / 2) :
    |Real.log (z 0) * Real.log (z 1) - eval z (logProductPolynomial n)| ≤
      ((n : ℝ) ^ 2 + 4 * (n + 1)) * ‖z - 1‖ ^ (n + 1) := by
  let ρ := ‖z - 1‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hx : |1 - z 0| ≤ ρ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (z - 1) 0
  have hy : |1 - z 1| ≤ ρ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (z - 1) 1
  let R := eval z (logProductPolynomial n)
  let A := logSum n (z 0)
  let B := logSum n (z 1)
  have ht : |A * B - R| ≤ (n : ℝ) ^ 2 * ρ ^ (n + 1) := by
    simpa only [A, B, R, logProductPolynomial, map_sum, map_mul, eval_C, map_pow, map_sub,
      map_one, eval_X] using abs_logProduct_tail n hx hy hz
  have hL : |Real.log (z 1)| ≤ (n : ℝ) + 2 :=
    (abs_log_le n hy hz).trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hA : |A| ≤ (n : ℝ) :=
    (abs_logSum n hx (by linarith : ρ ≤ 1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  have h₁ : |(Real.log (z 0) - A) * Real.log (z 1)| ≤
      (2 * ρ ^ (n + 1)) * ((n : ℝ) + 2) := by
    rw [abs_mul]
    exact mul_le_mul (logSum_error n hx hz) hL (abs_nonneg _) (by positivity)
  have h₂ : |A * (Real.log (z 1) - B)| ≤ (n : ℝ) * (2 * ρ ^ (n + 1)) := by
    rw [abs_mul]
    exact mul_le_mul hA (logSum_error n hy hz) (abs_nonneg _) (Nat.cast_nonneg _)
  change |Real.log (z 0) * Real.log (z 1) - R| ≤ _
  rw [show Real.log (z 0) * Real.log (z 1) - R =
    ((Real.log (z 0) - A) * Real.log (z 1) + A * (Real.log (z 1) - B)) + (A * B - R) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h₁ h₂) ht).trans_eq (by ring)))

/-- Place a two-variable polynomial in the coordinates of the chosen two readouts. -/
@[expose] public def readoutIndices (i j : Fin 4) (a : Fin 2) : Fin 4 :=
  if a = 0 then i else j

/-- The two log readouts at the same centre use one difference polynomial. -/
@[expose] public noncomputable def logDifferencePolynomial (n : ℕ) (i j : Fin 4) :
    MvPolynomial (Fin 4) ℝ :=
  rename (fun _ => i) (logPolynomial n) - rename (fun _ => j) (logPolynomial n)

/-- The product polynomial is expanded before taking either of the two differences. -/
@[expose] public noncomputable def logDifferenceProductPolynomial (n : ℕ) (i j a b : Fin 4) :
    MvPolynomial (Fin 4) ℝ :=
  rename (readoutIndices i a) (logProductPolynomial n) -
    rename (readoutIndices i b) (logProductPolynomial n) -
    (rename (readoutIndices j a) (logProductPolynomial n) -
      rename (readoutIndices j b) (logProductPolynomial n))

public theorem logDifferencePolynomial_degree (n : ℕ) (i j : Fin 4) :
    (logDifferencePolynomial n i j).totalDegree ≤ n :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_rename_le _ _).trans (logPolynomial_degree n))
    ((totalDegree_rename_le _ _).trans (logPolynomial_degree n)))

public theorem logDifferenceProductPolynomial_degree (n : ℕ) (i j a b : Fin 4) :
    (logDifferenceProductPolynomial n i j a b).totalDegree ≤ n := by
  have h (c d : Fin 4) :
      (rename (readoutIndices c d) (logProductPolynomial n)).totalDegree ≤ n :=
    (totalDegree_rename_le _ _).trans (logProductPolynomial_degree n)
  have he (c d e f : Fin 4) :
      (rename (readoutIndices c d) (logProductPolynomial n) -
        rename (readoutIndices e f) (logProductPolynomial n)).totalDegree ≤ n :=
    (totalDegree_sub _ _).trans (max_le (h c d) (h e f))
  exact (totalDegree_sub _ _).trans (max_le (he i a i b) (he j a j b))

public theorem logDifferencePolynomial_error (n : ℕ) (i j : Fin 4) (z : Fin 4 → ℝ)
    (hz : ‖z - 1‖ ≤ 1 / 2) :
    |Real.log (z i) - Real.log (z j) - eval z (logDifferencePolynomial n i j)| ≤
      4 * ‖z - 1‖ ^ (n + 1) := by
  have h (a : Fin 4) : |1 - z a| ≤ ‖z - 1‖ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (z - 1) a
  change |Real.log (z i) - Real.log (z j) - eval z (logDifferencePolynomial n i j)| ≤ _
  simp only [logDifferencePolynomial, map_sub, eval_rename, logPolynomial, map_sum,
    map_mul, eval_C, map_pow, map_one, eval_X, Function.comp_apply]
  change |Real.log (z i) - Real.log (z j) - (logSum n (z i) - logSum n (z j))| ≤ _
  rw [show Real.log (z i) - Real.log (z j) - (logSum n (z i) - logSum n (z j)) =
    (Real.log (z i) - logSum n (z i)) - (Real.log (z j) - logSum n (z j)) by ring]
  exact (abs_sub _ _).trans ((add_le_add (logSum_error n (h i) hz)
    (logSum_error n (h j) hz)).trans_eq (by ring))

public theorem logDifferenceProductPolynomial_error (n : ℕ) (i j a b : Fin 4) (z : Fin 4 → ℝ)
    (hz : ‖z - 1‖ ≤ 1 / 2) :
    |(Real.log (z i) - Real.log (z j)) * (Real.log (z a) - Real.log (z b)) -
        eval z (logDifferenceProductPolynomial n i j a b)| ≤
      4 * ((n : ℝ) ^ 2 + 4 * (n + 1)) * ‖z - 1‖ ^ (n + 1) := by
  let L (c : Fin 4) := Real.log (z c)
  let Q (c d : Fin 4) := eval z (rename (readoutIndices c d) (logProductPolynomial n))
  let C := ((n : ℝ) ^ 2 + 4 * (n + 1))
  let R := ‖z - 1‖
  have h (c d : Fin 4) : |L c * L d - Q c d| ≤ C * R ^ (n + 1) := by
    let w : Fin 2 → ℝ := z ∘ readoutIndices c d
    have hw : ‖w - 1‖ ≤ R := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun t =>
      norm_le_pi_norm (z - 1) (readoutIndices c d t)
    have he := logProductPolynomial_error n w (hw.trans hz)
    have he' : |L c * L d - Q c d| ≤ C * ‖w - 1‖ ^ (n + 1) := by
      simpa only [L, Q, C, w, eval_rename, Function.comp_apply, readoutIndices, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false] using he
    exact he'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (by
      dsimp [C]; positivity))
  change |(L i - L j) * (L a - L b) - eval z (logDifferenceProductPolynomial n i j a b)| ≤ _
  simp only [logDifferenceProductPolynomial, map_sub]
  change |(L i - L j) * (L a - L b) - (Q i a - Q i b - (Q j a - Q j b))| ≤ _
  rw [show (L i - L j) * (L a - L b) - (Q i a - Q i b - (Q j a - Q j b)) =
    (L i * L a - Q i a - (L i * L b - Q i b)) -
      (L j * L a - Q j a - (L j * L b - Q j b)) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  exact (add_le_add (add_le_add (h i a) (h i b)) (add_le_add (h j a) (h j b))).trans_eq
    (by change _ = 4 * C * R ^ (n + 1); ring)

end KPZ.CovarianceExpansion
