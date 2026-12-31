module

public import Phi44Eps.Proofs.S6.Removal.SignMean
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lowering the coupling of one pair

If the coupling of the pair `{x,y}` is lowered by `t`, then the weight of `σ` is multiplied by `exp(-tσ(x)σ(y)) = cosh t - σ(x)σ(y) sinh t`. So the change of a mean is an exact
multiple of a covariance. This replaces the derivative in line 1391 of the paper, and no minimiser has to be differentiated.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SetRemoval

open Signs

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- The matrix with the entry one at `(x,y)` and at `(y,x)`. -/
@[expose] def pairMatrix (x y : V) : Matrix V V ℝ := fun a b => (if a = x ∧ b = y then 1 else 0) + if a = y ∧ b = x then 1 else 0

theorem sum_pairMatrix (x y : V) (F : V → V → ℝ) : ∑ a, ∑ b, pairMatrix x y a b * F a b = F x y + F y x := by
  simp only [pairMatrix, add_mul, sum_add_distrib, ite_and, ite_mul, one_mul, zero_mul]
  simp

private theorem signWeight_pair (J : Matrix V V ℝ) (x y : V) (t : ℝ) (s : V → ℤˣ) :
    signWeight 1 (J - t • pairMatrix x y) 0 s = signWeight 1 J 0 s * (Real.cosh t - Real.sinh t * (signField 1 s x * signField 1 s y)) := by
  have h := sum_pairMatrix x y fun a b => signField 1 s a * signField 1 s b
  have e : ferroExponent (J - t • pairMatrix x y) 0 (signField 1 s) = ferroExponent J 0 (signField 1 s) + -(t * (signField 1 s x * signField 1 s y)) := by
    have e' : ∑ a, ∑ b, (J - t • pairMatrix x y) a b * signField 1 s a * signField 1 s b =
        ∑ a, ∑ b, J a b * signField 1 s a * signField 1 s b - t * ∑ a, ∑ b, pairMatrix x y a b * (signField 1 s a * signField 1 s b) := by
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [ferroExponent, ferroExponent, e', h]
    ring
  rw [signWeight, signWeight, e, Real.exp_add]
  congr 1
  have hp : signField 1 s x * signField 1 s y = 1 ∨ signField 1 s x * signField 1 s y = -1 := by
    rw [signField_one_apply, signField_one_apply]
    rcases Int.units_eq_one_or (s x) with h | h <;> rcases Int.units_eq_one_or (s y) with h' | h' <;> simp [h, h']
  rcases hp with hp | hp <;> rw [hp, Real.cosh_eq, Real.sinh_eq]
  · rw [mul_one]
    ring
  · rw [mul_neg, mul_one, neg_neg]
    ring

/-- If a mean decreases at least with the rate `2η` when the coupling of `{x,y}` is lowered by `t`, then its covariance with `σ(x)σ(y)` is at least `η/2`. -/
theorem covariance_of_decrease (J : Matrix V V ℝ) (x y : V) (F : (V → ℤˣ) → ℝ) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (h : signMean (J - t • pairMatrix x y) F + 2 * η * t ≤ signMean J F) :
    η / 2 ≤ signMean J (fun s => F s * (signField 1 s x * signField 1 s y)) - signMean J F * signTwoPoint J x y := by
  have hZ := (sum_signWeight_pos 1 J 0).ne'
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hs' : Real.sinh t ≤ 2 * t := by
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t) (by rw [abs_of_pos ht]; linarith))).2
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := -t) (by rw [abs_neg, abs_of_pos ht]; linarith))).1
    rw [abs_of_pos ht] at h1
    rw [abs_neg, abs_of_pos ht] at h2
    rw [Real.sinh_eq]
    linarith
  have hd : 1 / 2 ≤ Real.cosh t - Real.sinh t * signTwoPoint J x y := by
    have h1 := Real.add_one_le_exp (-t)
    have h2 := mul_le_mul_of_nonneg_left (signTwoPoint_le_one J x y) hs.le
    have h3 := Real.cosh_sub_sinh t
    linarith
  have hmean : signMean (J - t • pairMatrix x y) F =
      (Real.cosh t * signMean J F - Real.sinh t * signMean J fun s => F s * (signField 1 s x * signField 1 s y)) /
        (Real.cosh t - Real.sinh t * signTwoPoint J x y) := by
    have e₁ : Real.cosh t * signMean J F - Real.sinh t * signMean J (fun s => F s * (signField 1 s x * signField 1 s y)) =
        signMean J fun s => (Real.cosh t - Real.sinh t * (signField 1 s x * signField 1 s y)) * F s := by
      rw [← signMean_const_mul, ← signMean_const_mul, ← signMean_sub]
      exact congrArg _ (funext fun s => by ring)
    have e₂ : Real.cosh t - Real.sinh t * signTwoPoint J x y = signMean J fun s => Real.cosh t - Real.sinh t * (signField 1 s x * signField 1 s y) := by
      have h1 := signMean_const_mul J (Real.cosh t) fun _ => 1
      rw [signMean_one] at h1
      rw [signMean_sub, signMean_const_mul, signTwoPoint_eq_mean]
      simpa using h1.symm
    rw [e₁, e₂, signMean, signMean, signMean, div_div_div_cancel_right₀ hZ]
    simp only [signWeight_pair, mul_assoc]
  rw [hmean] at h
  set A := signMean J fun s => F s * (signField 1 s x * signField 1 s y)
  set E := signMean J F
  set G := signTwoPoint J x y
  have hd0 : 0 < Real.cosh t - Real.sinh t * G := by linarith
  rw [← le_sub_iff_add_le, div_le_iff₀ hd0] at h
  by_contra hc
  have h1 := mul_lt_mul_of_pos_left (not_le.1 hc) hs
  have h2 : Real.sinh t * (η / 2) ≤ 2 * t * (η / 2) := mul_le_mul_of_nonneg_right hs' (by positivity)
  have h3 : 2 * η * t * (1 / 2) ≤ 2 * η * t * (Real.cosh t - Real.sinh t * G) := mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

end Phi44Eps.Proofs.SetRemoval
