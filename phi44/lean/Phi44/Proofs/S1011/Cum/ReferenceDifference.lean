module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S1011.Gauss.Comparison
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Changing the reference precision in the lower-order derivative bound

The perturbation of the Gaussian potential in Lemma 11.7, paper line 3718.
-/

public section

open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {N : ℕ} [NeZero N]

/-- A precision change decaying at rate r contributes its size to
the gradient and Hessian bounds at any smaller rate. -/
theorem reference_precision_derivative_change (H : TorusField N → ℝ)
    (C D : Matrix (TorusSite N) (TorusSite N) ℝ) {a d r ρ : ℝ} (hρ : ρ ≤ r)
    (hd : 0 ≤ d)
    (hCD : ∀ x y, |C x y - D x y| ≤ d * Real.exp (-r * torusDist x y))
    (h₁ : ∀ φ x, |derivEntry 1 H φ ![x] - (C *ᵥ φ) x| ≤ a * envGrowth ρ 1 ![x] φ)
    (h₂ : ∀ φ x y, |hessian H φ x y - C x y| ≤ a * envGrowth ρ 1 ![x,y] φ) :
    (∀ φ x, |derivEntry 1 H φ ![x] - (D *ᵥ φ) x| ≤ (a + d) * envGrowth ρ 1 ![x] φ) ∧
    ∀ φ x y, |hessian H φ x y - D x y| ≤ (a + d) * envGrowth ρ 1 ![x,y] φ := by
  have ha (x y : TorusSite N) : |C x y - D x y| ≤ d * Real.exp (-ρ * torusDist x y) :=
    (hCD x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hρ) (Real.sqrt_nonneg _))) hd)
  have he (φ : TorusField N) (x : TorusSite N) :
      |(C *ᵥ φ) x - (D *ᵥ φ) x| ≤ d * envGrowth ρ 1 ![x] φ := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (y : TorusSite N) : |(C x y - D x y) * φ y| ≤
        d * Real.exp (-ρ * torusDist x y + |φ y|) := by
      rw [abs_mul, Real.exp_add, ← mul_assoc]
      exact mul_le_mul (ha x y) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hd
    unfold envGrowth
    simpa only [Pi.one_apply, one_mul, Fin.sum_univ_one, Matrix.cons_val_zero,
      coercive_dist_self, mul_zero, Real.exp_zero] using
      Finset.single_le_sum (f := fun u => Real.exp (-ρ * torusDist u x) *
        ∑ y, Real.exp (-ρ * torusDist u y + |φ y|)) (fun _ _ => by positivity) (Finset.mem_univ x)
  constructor
  · intro φ x
    rw [add_mul]
    exact (abs_sub_le _ ((C *ᵥ φ) x) _).trans (add_le_add (h₁ φ x) (he φ x))
  · intro φ x y
    rw [add_mul]
    refine (abs_sub_le _ (C x y) _).trans (add_le_add (h₂ φ x y)
      ((ha x y).trans (mul_le_mul_of_nonneg_left ?_ hd)))
    refine (stepA_exp_le_env le_rfl _ _).trans ?_
    unfold env envGrowth
    refine Finset.sum_le_sum fun z _ => le_mul_of_one_le_right
      (by rw [Pi.one_apply, one_mul]; exact Real.exp_nonneg _) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun u => Real.exp (-ρ * torusDist z u + |φ u|)) (fun _ _ => by positivity) (Finset.mem_univ z))
    rw [coercive_dist_self, mul_zero, zero_add]
    exact Real.one_le_exp (abs_nonneg _)

/-- The first and second derivative envelopes of the difference from
the common-side Gaussian energy. -/
theorem reference_energy_difference (H : TorusField N → ℝ) (hH : ContDiff ℝ ∞ H)
    (C D : Matrix (TorusSite N) (TorusSite N) ℝ) (hD : D.IsSymm) {a d r ρ : ℝ} (hρ : ρ ≤ r)
    (hd : 0 ≤ d)
    (hCD : ∀ x y, |C x y - D x y| ≤ d * Real.exp (-r * torusDist x y))
    (h₁ : ∀ φ x, |derivEntry 1 H φ ![x] - (C *ᵥ φ) x| ≤ a * envGrowth ρ 1 ![x] φ)
    (h₂ : ∀ φ x y, |hessian H φ x y - C x y| ≤ a * envGrowth ρ 1 ![x,y] φ) :
    let V := fun φ : TorusField N => 1 / 2 * (φ ⬝ᵥ (D *ᵥ φ))
    DerivBound ρ 1 (fun φ => H φ - V φ) (a + d) ∧ DerivBound ρ 2 (fun φ => H φ - V φ) (a + d) := by
  obtain ⟨hg, hh⟩ := reference_precision_derivative_change H C D hρ hd hCD h₁ h₂
  exact Phi44.Proofs.gauss_difference_deriv hH hD hg hh

end Phi44.Proofs.Cum
