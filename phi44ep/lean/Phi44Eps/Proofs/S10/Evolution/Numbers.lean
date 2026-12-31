module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Elementary inequalities for the weights in e.fix.dilation (paper, lines 3633–3647)

The norm of a difference of tests times the weight is at most `C max(t^s, t^400) ≤ C u^s (1 + diam b)^400`, with `t = u (1 + diam b)`. The exponent is `n` in the proofs, and `cap` is the constant.
-/

noncomputable section

namespace Phi44Eps.Proofs.KernelEvolution

/-- The constant `36^400`. -/
@[irreducible] public def cap : ℝ := 36 ^ 400

public theorem cap_pos : 0 < cap := by
  unfold cap
  exact pow_pos (by norm_num) _

private theorem pow_split {u D : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) {k n : ℕ} (hk : k ≤ n) : (u * D) ^ n ≤ u ^ k * D ^ n := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu hu1 hk) (pow_nonneg (zero_le_one.trans hD) _)

private theorem small_pow {A K : ℝ} (hA : 0 ≤ A) (h : A ≤ K) (hK : K ≤ 36) (n : ℕ) : A ^ n ≤ 36 ^ n := pow_le_pow_left₀ hA (h.trans hK) n

private theorem large_pow {u D A : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 36 * (u * D)) {k n : ℕ} (hk : k ≤ n) :
    A ^ n ≤ 36 ^ n * (u ^ k * D ^ n) := by
  refine (pow_le_pow_left₀ hA h n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_split hu hu1 hD hk) (by positivity)

private theorem one_bound {u D A : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 9 * (1 + u * D)) {n : ℕ} (hn : 1 ≤ n) :
    min 1 (3 * (u * D)) * A ^ n ≤ 3 * 36 ^ n * u * D ^ n := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  rcases le_or_gt (u * D) 1 with ht | ht
  · have h1 : A ^ n ≤ 36 ^ n := small_pow hA (K := 18) (by linarith only [h, ht]) (by norm_num) n
    calc min 1 (3 * (u * D)) * A ^ n ≤ 3 * (u * D) * 36 ^ n := mul_le_mul (min_le_right _ _) h1 (pow_nonneg hA _) (by positivity)
      _ = 3 * 36 ^ n * u * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) (by positivity)
  · have h1 := large_pow hu hu1 hD hA (by linarith only [h, ht]) hn
    calc min 1 (3 * (u * D)) * A ^ n ≤ 1 * (36 ^ n * (u ^ 1 * D ^ n)) := mul_le_mul (min_le_left _ _) h1 (pow_nonneg hA _) zero_le_one
      _ = 36 ^ n * u * D ^ n := by ring
      _ ≤ 3 * (36 ^ n * u * D ^ n) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring

private theorem sq_le {u D t : ℝ} (hD : 1 ≤ D) (ht0 : 0 ≤ t) (ht : t ≤ 3 * (u * D)) {n : ℕ} (hn : 2 ≤ n) : t ^ 2 ≤ 9 * u ^ 2 * D ^ n := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  calc t ^ 2 ≤ (3 * (u * D)) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    _ = 9 * u ^ 2 * D ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hn) (by positivity)

private theorem two_small {u D A t : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 11) (ht0 : 0 ≤ t) (ht : t ≤ 3 * (u * D)) {n : ℕ} (hn : 2 ≤ n) :
    t ^ 2 * A ^ n ≤ 9 * 36 ^ n * u ^ 2 * D ^ n := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  calc t ^ 2 * A ^ n ≤ 9 * u ^ 2 * D ^ n * 36 ^ n := mul_le_mul (sq_le hD ht0 ht hn) (small_pow hA h (by norm_num) n) (pow_nonneg hA _) (by positivity)
    _ = _ := by ring

private theorem two_linear {u D A t : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 11) (ht1 : 1 < t) (ht : t ≤ 3 * (u * D)) {n : ℕ} (hn : 2 ≤ n) :
    t * A ^ n ≤ 9 * 36 ^ n * u ^ 2 * D ^ n := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hA n)) (two_small hD hA h (zero_le_one.trans ht1.le) ht hn)
  exact le_self_pow₀ ht1.le two_ne_zero

private theorem two_large {u D A t : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 9 * (1 + u * D)) (ht1 : 1 < t) (ht : t ≤ 3 * (u * D)) {n : ℕ} (hn : 2 ≤ n) :
    A ^ n ≤ 36 ^ n * u ^ 2 * D ^ n :=
  (large_pow hu hu1 hD hA (by linarith only [h, ht, ht1]) hn).trans_eq (mul_assoc _ _ _).symm

variable {u D A t : ℝ}

public theorem cap_zero (hA : 0 ≤ A) (h : A ≤ 9 * D) (hD : 1 ≤ D) : A ^ 400 ≤ cap * D ^ 400 := by
  have h1 := large_pow (u := 1) zero_le_one le_rfl hD hA (by linarith only [h, hD]) (k := 0) (Nat.zero_le 400)
  rw [pow_zero, one_mul] at h1
  unfold cap
  exact h1

public theorem cap_one (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 9 * (1 + u * D)) : min 1 (3 * (u * D)) * A ^ 400 ≤ 3 * cap * u * D ^ 400 := by
  unfold cap
  exact one_bound hu hu1 hD hA h (by decide)

public theorem cap_two_small (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 11) (ht0 : 0 ≤ t) (ht : t ≤ 3 * (u * D)) : t ^ 2 * A ^ 400 ≤ 9 * cap * u ^ 2 * D ^ 400 := by
  unfold cap
  exact two_small hD hA h ht0 ht (by decide)

public theorem cap_two_linear (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 11) (ht1 : 1 < t) (ht : t ≤ 3 * (u * D)) : t * A ^ 400 ≤ 9 * cap * u ^ 2 * D ^ 400 := by
  unfold cap
  exact two_linear hD hA h ht1 ht (by decide)

public theorem cap_two_large (hu : 0 ≤ u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (hA : 0 ≤ A) (h : A ≤ 9 * (1 + u * D)) (ht1 : 1 < t) (ht : t ≤ 3 * (u * D)) :
    A ^ 400 ≤ cap * u ^ 2 * D ^ 400 := by
  unfold cap
  exact two_large hu hu1 hD hA h ht1 ht (by decide)

end Phi44Eps.Proofs.KernelEvolution
