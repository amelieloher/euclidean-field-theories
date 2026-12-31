module

public import Phi44.Proofs.S12.OneLink.Star
import Mathlib.Tactic.Linarith

/-!
# Elimination of one summation variable (Lemma 12.1)

`oneLink_elim`: if `f(w) ≤ e^{-κ(|w - c| + T(w))}` with `T ≥ 0` and `|w - c| + T(w) ≥ D` for all `w`, then
`∑_w f(w) ≤ M(κ/2) e^{-(κ/2) D}`. This is the step used repeatedly to bound the nested sums of the one-link estimates.
-/

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

public theorem oneLink_elim {κ : ℝ} (hκ : 0 < κ) (c : TorusSite N) (D : ℝ) (f T : TorusSite N → ℝ)
    (hT : ∀ w, 0 ≤ T w) (hD : ∀ w, D ≤ torusDist w c + T w)
    (hf : ∀ w, f w ≤ Real.exp (-κ * (torusDist w c + T w))) :
    ∑ w, f w ≤ coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * D) := by
  calc ∑ w, f w ≤ ∑ w, Real.exp (-(κ / 2) * torusDist w c) * Real.exp (-(κ / 2) * D) := by
        refine Finset.sum_le_sum fun w _ => (hf w).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := hT w
        have h2 := coercive_dist_nonneg w c
        have h3 := hD w
        nlinarith [mul_le_mul_of_nonneg_left h3 hκ.le, mul_nonneg hκ.le h1, mul_nonneg hκ.le h2]
    _ = (∑ w, Real.exp (-(κ / 2) * torusDist w c)) * Real.exp (-(κ / 2) * D) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (oneLink_star1 (by positivity) c) (Real.exp_nonneg _)

end Phi44.Proofs
