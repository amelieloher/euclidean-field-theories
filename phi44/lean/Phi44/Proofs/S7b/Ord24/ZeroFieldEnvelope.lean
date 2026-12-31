module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry

/-!
# Removing the growing factor at the zero field

The exponential mass of the torus controls the cost of passing from
the growing envelope in Corollary 7.12 to the envelope used in
Steps 4, 5 and 7 of Proposition 7.13 (paper lines 1467–1518).
-/

open Finset

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N]

/-- At the zero field, bound the growing envelope at a weaker positive
rate using the uniform exponential mass. -/
public theorem zeroFieldEnvelope {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) {k : ℕ} (ys : Fin k → TorusSite N) :
    envGrowth r w ys 0 ≤ convexExpMass q * env q w ys := by
  have hex (d : ℝ) (hd : 0 ≤ d) : Real.exp (-r * d) ≤ Real.exp (-q * d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hqr) hd)
  have hdist (x y : TorusSite N) : 0 ≤ torusDist x y := by unfold torusDist; positivity
  unfold envGrowth env
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.zero_apply, abs_zero, add_zero]
  have hsum : ∑ u, Real.exp (-r * torusDist x u) ≤ convexExpMass q :=
    (sum_le_sum fun u _ => hex _ (hdist x u)).trans (convex_sum_exp q hq x)
  rw [mul_comm (convexExpMass q)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hex _ (sum_nonneg fun i _ => hdist x (ys i))) (hw x))
    hsum (sum_nonneg fun _ _ => Real.exp_nonneg _) (mul_nonneg (hw x) (Real.exp_nonneg _))

end Phi44.Proofs.Ord24
