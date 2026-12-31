module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Adm.Calculus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Diagonal evaluation after column contraction

The identity in paper line 1497 evaluates the transported quartic
tensor by applying the original fine tensor to the transported field.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs.Ord24

variable {N n : ℕ} [NeZero N] [NeZero n]

/-- Contracting an entry tensor and then evaluating it at a field
is equivalent to evaluating the fine tensor at the column sum. -/
public theorem contractDiagonal {k : ℕ}
    (J : Matrix (TorusSite N) (TorusSite n) ℝ)
    (P : (Fin k → TorusSite N) → ℝ) (f : TorusField n) :
    (∑ ys : Fin k → TorusSite n, contract (fun _ => J) P ys * ∏ i, f (ys i)) =
      ∑ xs : Fin k → TorusSite N, P xs * ∏ i, (J *ᵥ f) (xs i) := by
  unfold contract
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun xs _ => ?_
  have h (ys : Fin k → TorusSite n) :
      P xs * (∏ i, J (xs i) (ys i)) * ∏ i, f (ys i) =
        P xs * ∏ i, J (xs i) (ys i) * f (ys i) := by
    rw [prod_mul_distrib]
    ring
  simp_rw [h]
  rw [← mul_sum]
  have hprod := Fintype.prod_sum (fun (i : Fin k) y => J (xs i) y * f y)
  exact congrArg (P xs * ·) hprod.symm

/-- The diagonal of the transported quartic jet used in clause (iii). -/
public theorem contractQuarticDifference
    (J : Matrix (TorusSite N) (TorusSite n) ℝ)
    (H : TorusField N → ℝ) (φ : TorusField N) (f : TorusField n) :
    let P := fun xs => derivEntry 4 H φ xs - derivEntry 4 H 0 xs
    (∑ ys : Fin 4 → TorusSite n, contract (fun _ => J) P ys * ∏ i, f (ys i)) =
      iteratedFDeriv ℝ 4 H φ (fun _ => J *ᵥ f) - iteratedFDeriv ℝ 4 H 0 (fun _ => J *ᵥ f) := by
  dsimp only
  rw [contractDiagonal, adm_tensor_expand, adm_tensor_expand, ← sum_sub_distrib]
  exact sum_congr rfl fun xs _ => by ring

end Phi44.Proofs.Ord24
