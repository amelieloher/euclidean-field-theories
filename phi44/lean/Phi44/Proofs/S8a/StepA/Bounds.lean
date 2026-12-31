module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Rows
import Phi44.Proofs.S8a.StepA.Shape
import Phi44.Proofs.S8a.StepA.Envelope

/-!
# Envelope and coefficient bounds for the fit

Paper lines 2041–2065 use the window and the small-coupling thresholds
to absorb the Step 1 error into the higher derivatives. The projected
error and sunset kernel are controlled by their weighted rows.
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {r ν t A K g a D : ℝ}

/-- The interpolation error is no larger than the remainder scale once
the allowance coefficient and the coupling have been absorbed. -/
public theorem stepA_error_absorb (hD : 0 ≤ D) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (ha : a ≤ A * g) (hKA : 2 * D * A ≤ K) (hgD : 2 * D * g ≤ 1) :
    D * (K * g^3 + a * g) ≤ K * g^2 := by
  have hh := mul_le_mul_of_nonneg_right ha (mul_nonneg hD hg)
  have hk := mul_le_mul_of_nonneg_right hKA (sq_nonneg g)
  have hgg := mul_le_mul_of_nonneg_right hgD (mul_nonneg hK (sq_nonneg g))
  nlinarith only [hh, hk, hgg]

/-- Monotonicity in the coefficient and rate of a growing envelope. -/
public theorem stepA_derivBound_mono {k : ℕ} {F : TorusField N → ℝ} {a₁ a₂ q r : ℝ}
    (h : DerivBound r k F a₁) (ha : a₁ ≤ a₂) (h₂ : 0 ≤ a₂) (hq : q ≤ r) :
    DerivBound q k F a₂ := by
  intro φ xs
  have hpos : 0 ≤ envGrowth r 1 xs φ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    positivity
  apply (h φ xs).trans
  refine (mul_le_mul_of_nonneg_right ha hpos).trans (mul_le_mul_of_nonneg_left ?_ h₂)
  unfold envGrowth
  simp only [Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    (Real.exp_nonneg _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  · exact Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_right (neg_le_neg hq) (Real.sqrt_nonneg _)) _)

/-- The normalized mass total is bounded away from zero at small mass. -/
public theorem stepA_mass_total_lower {τ t : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    (1 / 4 : ℝ) ≤ ((1 + t * τ)⁻¹)^2 := by
  have hp : 0 < 1 + t * τ := by linarith only [mul_nonneg ht.1.le hτ.1]
  have hu : 1 + t * τ ≤ 2 := by
    nlinarith only [mul_le_mul ht.2 hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hi : (1 / 2 : ℝ) ≤ (1 + t * τ)⁻¹ := by
    simpa only [one_div] using inv_anti₀ hp hu
  simpa only [div_pow, one_pow, show (2 : ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hi 2

/-- The projection on the fitted stiffness preserves the order of the
entrywise error. -/
public theorem stepA_shape_bound (hr : 0 < r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hT : 1 / 4 ≤ matrixTotal (refInvDerivT b m N ν t))
    (hS : |secondMoment (refInvDerivT b m N ν t)| ≤ D)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : ∀ x y, |F x y| ≤ A * env (2 * r) 1 ![x, y]) :
    |shapeDefect b m N ν t F| ≤ (2 / r^2 + 4 * D) * (convexExpMass r)^2 * A := by
  obtain ⟨hF₀, hF₂⟩ := stepA_rowFunctionals hr F (stepA_weightedRow_le hr hA F hF 0)
  have hpos : 0 < matrixTotal (refInvDerivT b m N ν t) := by linarith only [hT]
  have hinv : (matrixTotal (refInvDerivT b m N ν t))⁻¹ ≤ 4 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hT
    norm_num at hh
    exact hh
  unfold shapeDefect
  refine (abs_sub _ _).trans ?_
  rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    _ ≤ (2 / r^2) * ((convexExpMass r)^2 * A) + ((convexExpMass r)^2 * A * D) * 4 := by
      exact add_le_add hF₂ (mul_le_mul
        (mul_le_mul hF₀ hS (abs_nonneg _) (by positivity)) hinv (inv_nonneg.mpr hpos.le) (by positivity))
    _ = _ := by ring

/-- The direct exponential decay bound implies the two-index envelope
bound at every weaker rate. -/
public theorem stepA_exp_le_env {q r : ℝ} (h : r ≤ q) (x y : TorusSite N) :
    Real.exp (-q * torusDist x y) ≤ env r 1 ![x, y] := by
  have hh : torusDist x x = 0 := by simp [torusDist, cdist]
  have he : Real.exp (-q * torusDist x y) ≤ Real.exp (-r * torusDist x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _))
  refine he.trans ?_
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [hh, zero_add] using Finset.single_le_sum
    (f := fun z => Real.exp (-r * (torusDist z x + torusDist z y)))
    (fun z _ => Real.exp_nonneg _) (Finset.mem_univ x)

/-- The weighted row bound is subadditive under matrix addition. -/
public theorem stepA_row_add (F G : Matrix (TorusSite N) (TorusSite N) ℝ) {a b : ℝ}
    (hF : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ a)
    (hG : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |G x y| ≤ b) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * |(F + G) x y| ≤ a + b := by
  refine le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (abs_add_le (F x y) (G x y))
    (Real.exp_nonneg _)) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hF x) (hG x)

/-- A scalar multiplies the weighted row bound by its absolute value. -/
public theorem stepA_row_smul (F : Matrix (TorusSite N) (TorusSite N) ℝ) (c : ℝ) {a : ℝ}
    (hF : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ a) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * |(c • F) x y| ≤ |c| * a := by
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, mul_left_comm (Real.exp _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)

end Phi44.Proofs
