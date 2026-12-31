module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Quartic
import Phi44.Proofs.S7.Convex.Envelope

/-!
# Entrywise quartic jet bounds in Step 1

The fourth derivative of the transported quartic is controlled by its
profile (paper line 2040). Contracting one index with the field gives
the corresponding growing envelope at order three.
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g r A : ℝ}

private theorem stepA_contractEnv (φ : TorusField N) {k : ℕ} (xs : Fin k → TorusSite N) :
    ∑ y, |φ y| * env r 1 (Fin.cons y xs) ≤ envGrowth r 1 xs φ := by
  simp only [envGrowth, env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_add, Real.exp_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => ?_
  have h : |φ y| ≤ Real.exp |φ y| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [show |φ y| * (Real.exp (-r * torusDist u y) * Real.exp (∑ i, -r * torusDist u (xs i))) =
      Real.exp (∑ i, -r * torusDist u (xs i)) * (Real.exp (-r * torusDist u y) * |φ y|) by ac_rfl]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)) (Real.exp_nonneg _)

/-- The bounds of orders three and four for the Wick quartic. -/
public theorem stepA_quarticDerivBound (hA : 0 ≤ A) (hg : 0 ≤ g)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hP : ∀ xs, |quarticProfile b m N ν t xs| ≤ A * env r 1 xs)
    (h4 : ∀ φ xs, derivEntry 4 (quarticPart b m N ν t g) φ xs =
      6 * ν^2 * g * quarticProfile b m N ν t xs) :
    DerivBound r 3 (quarticPart b m N ν t g) (24 * A * g) ∧
    DerivBound r 4 (quarticPart b m N ν t g) (24 * A * g) := by
  have hc : 0 ≤ 6 * ν^2 * g := by positivity
  have hb : 6 * ν^2 * g ≤ 24 * g := by
    have hh := pow_le_pow_left₀ (show 0 ≤ ν by linarith only [hν.1]) hν.2 2
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) hg
  have hp (xs : Fin 4 → TorusSite N) :
      |6 * ν^2 * g * quarticProfile b m N ν t xs| ≤ 24 * A * g * env r 1 xs := by
    rw [abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ (24 * g) * (A * env r 1 xs) :=
        mul_le_mul hb (hP xs) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · intro φ xs
    rw [stepA_quartic_third]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y, |φ y| * (24 * A * g * env r 1 (Fin.cons y xs)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
      _ = (24 * A * g) * ∑ y, |φ y| * env r 1 (Fin.cons y xs) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (stepA_contractEnv φ xs) (by positivity)
  · intro φ xs
    rw [h4]
    exact (hp xs).trans (mul_le_mul_of_nonneg_left (convex_env_le_growth r xs φ) (by positivity))

end Phi44.Proofs
