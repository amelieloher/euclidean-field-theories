module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Statements.S9.Amplitude
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Matrices in the norms with weights

Paper `paper/phi44eps.tex`, lines 8211–8234: the two elementary estimates behind e.upper.row and e.upper.conv. Both use the Cauchy–Schwarz inequality with a kernel as weight, and the shift
`1 + |h|_{R,x} ≤ (1 + |x-y|/R)(1 + |h|_{R,y})` (e.src.shift).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.BlockWeights

variable {N : ℕ} {ε R : ℝ}

/-- `1 + |x|/R`. -/
@[expose] noncomputable def dist (R : ℝ) (x : TorusSite N) : ℝ := 1 + torusNorm x / R

/-- `1 + |h|_{R,x}`. -/
@[expose] noncomputable def amp (ε R : ℝ) (h : TorusField N) (x : TorusSite N) : ℝ := 1 + torusSourceAmplitude N ε R x h

theorem one_le_dist (hR : 0 < R) (x : TorusSite N) : 1 ≤ dist R x :=
  le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg x) hR.le)

theorem amplitude_nonneg (hR : 0 < R) (h : TorusField N) (x : TorusSite N) : 0 ≤ torusSourceAmplitude N ε R x h :=
  amplitudeFrom_nonneg hR fun _ => FiniteSet.torusNorm_nonneg _

theorem amp_nonneg (hR : 0 < R) (h : TorusField N) (x : TorusSite N) : 0 ≤ amp ε R h x := add_nonneg zero_le_one (amplitude_nonneg hR h x)

variable [NeZero N]

theorem dist_comm (x y : TorusSite N) : dist R (x - y) = dist R (y - x) := by
  rw [dist, dist, ← ObsSize.torusNorm_neg (x - y), neg_sub]

theorem amp_shift (hR : 0 < R) (h : TorusField N) (x y : TorusSite N) : amp ε R h x ≤ dist R (x - y) * amp ε R h y :=
  torusAmplitudeShift N ε R h x y hR

theorem amp_pow_shift (hR : 0 < R) (h : TorusField N) (x y : TorusSite N) (m : ℕ) : amp ε R h x ^ m ≤ dist R (x - y) ^ m * amp ε R h y ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (amp_nonneg hR h x) (amp_shift hR h x y) m

/-- A symmetric matrix whose rows have the sums `∑_y (1+|x-y|/R)^k |M(x,y)| ≤ K (1+|h|_{R,x})^k` satisfies `|M f|² ≤ K² ∑_y (1+|h|_{R,y})^{2k} f(y)²` (the computation of lines 8219–8222). -/
theorem sum_mulVec_sq_le (hR : 0 < R) (h : TorusField N) {M : Matrix (TorusSite N) (TorusSite N) ℝ} (hM : ∀ x y, M x y = M y x) {k : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ x, ∑ y, dist R (x - y) ^ k * |M x y| ≤ K * amp ε R h x ^ k) (f : TorusField N) :
    ∑ x, (M *ᵥ f) x ^ 2 ≤ K ^ 2 * ∑ y, amp ε R h y ^ (2 * k) * f y ^ 2 := by
  have hw (x : TorusSite N) : 0 ≤ amp ε R h x := amp_nonneg hR h x
  have hd (x : TorusSite N) (m : ℕ) : 1 ≤ dist R x ^ m := one_le_pow₀ (one_le_dist hR x)
  have h1 (x : TorusSite N) : (M *ᵥ f) x ^ 2 ≤ K * ∑ y, f y ^ 2 * (amp ε R h x ^ k * |M x y|) := by
    have h2 : (∑ y, M x y * f y) ^ 2 ≤ (∑ y, |M x y|) * ∑ y, |M x y| * f y ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => abs_nonneg _) (fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun y _ => by
        rw [mul_pow, ← sq_abs (M x y)]
        exact (by ring : |M x y| ^ 2 * f y ^ 2 = |M x y| * (|M x y| * f y ^ 2)).le
    have h3 : ∑ y, |M x y| ≤ K * amp ε R h x ^ k :=
      (sum_le_sum fun y _ => le_mul_of_one_le_left (abs_nonneg _) (hd (x - y) k)).trans (hrow x)
    refine (h2.trans (mul_le_mul_of_nonneg_right h3 (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))).trans_eq ?_
    rw [mul_assoc, mul_sum]
    exact congrArg _ (sum_congr rfl fun y _ => by ring)
  have h4 (y : TorusSite N) : ∑ x, amp ε R h x ^ k * |M x y| ≤ K * amp ε R h y ^ (2 * k) := by
    calc ∑ x, amp ε R h x ^ k * |M x y| ≤ ∑ x, amp ε R h y ^ k * (dist R (y - x) ^ k * |M y x|) := sum_le_sum fun x _ => by
          rw [hM y x, ← mul_assoc, mul_comm (amp ε R h y ^ k), ← dist_comm x y]
          exact mul_le_mul_of_nonneg_right (amp_pow_shift hR h x y k) (abs_nonneg _)
      _ ≤ amp ε R h y ^ k * (K * amp ε R h y ^ k) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow y) (pow_nonneg (hw y) k)
      _ = _ := by rw [two_mul, pow_add]; ring
  calc ∑ x, (M *ᵥ f) x ^ 2 ≤ ∑ x, K * ∑ y, f y ^ 2 * (amp ε R h x ^ k * |M x y|) := sum_le_sum fun x _ => h1 x
    _ = K * ∑ y, f y ^ 2 * ∑ x, amp ε R h x ^ k * |M x y| := by
        rw [← mul_sum, sum_comm]
        exact congrArg _ (sum_congr rfl fun y _ => (mul_sum _ _ _).symm)
    _ ≤ K * ∑ y, f y ^ 2 * (K * amp ε R h y ^ (2 * k)) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h4 y) (sq_nonneg _)) hK
    _ = _ := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring

/-- Young's inequality with weights (e.upper.conv, line 8231). -/
theorem sum_conv_sq_le (hR : 0 < R) (h a f : TorusField N) {m : ℕ} (hm : m ≤ 40) :
    ∑ x, amp ε R h x ^ m * (∑ y, a (x - y) * f y) ^ 2 ≤ (∑ x, |a x| * dist R x ^ 20) ^ 2 * ∑ x, amp ε R h x ^ m * f x ^ 2 := by
  set A : ℝ := ∑ x, |a x| * dist R x ^ 20 with hA
  have hd0 (x : TorusSite N) : 0 < dist R x := zero_lt_one.trans_le (one_le_dist hR x)
  have hb (x : TorusSite N) : 0 ≤ |a x| * dist R x ^ 20 := mul_nonneg (abs_nonneg _) (pow_nonneg (hd0 x).le _)
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => hb x
  have h1 (x : TorusSite N) : (∑ y, a (x - y) * f y) ^ 2 ≤ A * ∑ y, |a (x - y)| * (dist R (x - y) ^ 20)⁻¹ * f y ^ 2 := by
    have h2 : ∑ y, |a (x - y)| * dist R (x - y) ^ 20 = A := (Equiv.subLeft x).sum_comp fun z => |a z| * dist R z ^ 20
    rw [← h2]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hb _) (fun y _ => by have := hd0 (x - y); positivity) fun y _ => ?_
    have h3 : dist R (x - y) ^ 20 ≠ 0 := (pow_pos (hd0 _) _).ne'
    rw [mul_pow, ← sq_abs (a (x - y))]
    refine le_of_eq ?_
    calc |a (x - y)| ^ 2 * f y ^ 2 = |a (x - y)| ^ 2 * f y ^ 2 * (dist R (x - y) ^ 20 * (dist R (x - y) ^ 20)⁻¹) := by rw [mul_inv_cancel₀ h3, mul_one]
      _ = _ := by ring
  have h4 (x y : TorusSite N) : amp ε R h x ^ m * (|a (x - y)| * (dist R (x - y) ^ 20)⁻¹ * f y ^ 2) ≤ amp ε R h y ^ m * f y ^ 2 * (|a (x - y)| * dist R (x - y) ^ 20) := by
    have h5 : 0 < dist R (x - y) ^ 20 := pow_pos (hd0 _) _
    have h6 : dist R (x - y) ^ m ≤ dist R (x - y) ^ 20 * dist R (x - y) ^ 20 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_dist hR _) hm
    have h7 : amp ε R h x ^ m * (dist R (x - y) ^ 20)⁻¹ ≤ amp ε R h y ^ m * dist R (x - y) ^ 20 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h5, mul_assoc, mul_comm]
      exact (amp_pow_shift hR h x y m).trans (mul_le_mul_of_nonneg_right h6 (pow_nonneg (amp_nonneg hR h y) m))
    calc _ = amp ε R h x ^ m * (dist R (x - y) ^ 20)⁻¹ * (|a (x - y)| * f y ^ 2) := by ring
      _ ≤ amp ε R h y ^ m * dist R (x - y) ^ 20 * (|a (x - y)| * f y ^ 2) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ x, A * ∑ y, amp ε R h y ^ m * f y ^ 2 * (|a (x - y)| * dist R (x - y) ^ 20) := sum_le_sum fun x _ => by
        refine (mul_le_mul_of_nonneg_left (h1 x) (pow_nonneg (amp_nonneg hR h x) m)).trans ?_
        rw [mul_left_comm, mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => h4 x y) hA0
    _ = A * ∑ y, amp ε R h y ^ m * f y ^ 2 * A := by
        rw [← mul_sum, sum_comm]
        refine congrArg _ (sum_congr rfl fun y _ => ?_)
        rw [← mul_sum]
        exact congrArg _ ((Equiv.subRight y).sum_comp fun z => |a z| * dist R z ^ 20)
    _ = _ := by rw [← sum_mul]; ring

end Phi44Eps.Proofs.BlockWeights
