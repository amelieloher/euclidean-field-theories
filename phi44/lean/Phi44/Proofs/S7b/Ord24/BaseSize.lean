module

public import Phi44.Proofs.S7b.Ord5.Remainders
import Phi44.Proofs.S7b.Ord5.Jets
import Phi44.Proofs.S7b.Ord5.LocalBounds

/-!
# Size of the unweighted base remainder

In the table of Step 2 (paper lines 1441–1451), retain separately the
small quartic coefficient and the fifth-order remainder of the base
energy. Step 5 uses the factor `ς²` of the quartic coefficient.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {m : ℕ} {K : AdmConstants} {ε ν t : ℝ} {H : TorusField N → ℝ}

/-- The size of the base remainder is proportional to `ς²ε² + ε³`.
The constant value at zero is retained because the scalar local
factor only bounds its first and second derivatives. -/
public theorem baseRemainderSize (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    (hBase : AdmBase K b m N ε H ν t) (hε : 0 ≤ ε) (hr : 0 < K.ϱ') :
    IsLocalFactor (K.ϱ' / 16) 5 ((K.ς ^ 2 * ε ^ 2 + ε ^ 3) * ordFiveLocalCost K.ϱ') 1
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder H {2} z) := by
  let B := K.ς ^ 2 * ε ^ 2 + ε ^ 3
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (x : TorusSite N) : 0 ≤ (1 : TorusField N) x := zero_le_one
  apply ordFive_remainder_factor hH {2} (by simp) hr hB hw
  · intro k hk hk' hk₀ xs
    have hW : 0 ≤ env K.ϱ' (1 : TorusField N) xs :=
      sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_nonneg _)
    have hz (ho : Odd k) : derivEntry k H 0 xs = 0 := by
      unfold derivEntry
      rw [ordFive_base_odd hH hEven ho, zero_apply]
    interval_cases k
    · rw [hz (by decide), abs_zero]
      exact mul_nonneg hB hW
    · exact (hk₀ (by simp)).elim
    · rw [hz (by decide), abs_zero]
      exact mul_nonneg hB hW
    · refine (hBase.2.2.2.1 xs).trans (mul_le_mul_of_nonneg_right ?_ hW)
      exact le_add_of_nonneg_right (pow_nonneg hε _)
  · intro z xs
    refine (hBase.2.2.2.2 z xs).trans (mul_le_mul_of_nonneg_right ?_
      (ordFive_growth_nonneg hw _ _))
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Phi44.Proofs.Ord24
