module

public import Phi44.Statements.S7b.ColumnContraction
import Mathlib.Tactic.Ring

/-!
# Averaging the fifth derivative before contracting columns

Proposition 7.13, lines 1507–1509 and 1513. The Gaussian average
preserves the input envelope, with growth evaluated at the mean field.
-/

open MeasureTheory Finset
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

/-- Averaging an entry bound using one exponential moment per site. -/
public theorem ordFive_average_envelope {k : ℕ} {r B E : ℝ} (hB : 0 ≤ B)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) (ys : Fin k → TorusSite N)
    (m : TorusField N) {F : TorusField N → ℝ} (hF : Integrable F μ)
    (hdom : ∀ z, |F z| ≤ B * envGrowth r w ys z)
    (he : ∀ x, Integrable (fun z => Real.exp |z x|) μ)
    (hmean : ∀ x, (∫ z, Real.exp |z x| ∂μ) ≤ E * Real.exp |m x|) :
    |∫ z, F z ∂μ| ≤ E * B * envGrowth r w ys m := by
  let a := fun x => w x * Real.exp (-r * ∑ i, torusDist x (ys i))
  let q := fun x u : TorusSite N => Real.exp (-r * torusDist x u)
  have heq (z : TorusField N) :
      envGrowth r w ys z = ∑ x, a x * ∑ u, q x u * Real.exp |z u| := by
    unfold envGrowth a q
    simp only [Real.exp_add]
  have hi (x : TorusSite N) : Integrable (fun z => ∑ u, q x u * Real.exp |z u|) μ :=
    integrable_finsetSum _ (fun u _ => (he u).const_mul _)
  have henv : Integrable (fun z => B * envGrowth r w ys z) μ := by
    simp only [heq]
    exact (integrable_finsetSum _ fun x _ => (hi x).const_mul (a x)).const_mul B
  calc
    _ ≤ ∫ z, |F z| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ z, B * envGrowth r w ys z ∂μ := integral_mono hF.abs henv hdom
    _ = B * ∑ x, a x * ∑ u, q x u * ∫ z, Real.exp |z u| ∂μ := by
      simp only [heq, integral_const_mul, integral_finsetSum _ (fun x _ => (hi x).const_mul (a x)),
        integral_finsetSum _ (fun u _ => (he u).const_mul (q _ u))]
    _ ≤ B * ∑ x, a x * ∑ u, q x u * (E * Real.exp |m u|) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hB
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmean u) (Real.exp_nonneg _))
        (mul_nonneg (hw x) (Real.exp_nonneg _))
    _ = _ := by
      rw [heq]
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by ring

/-- Componentwise column bounds give the mean-field hypothesis of
Lemma 7.8 with a single constant. -/
public theorem ordFive_mean_bound {b N' : ℕ} [NeZero b] [NeZero N']
    {c₀ ζ C : ℝ} (hC : 0 ≤ C)
    (J : Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (hJ : ∀ x y, (b : ℝ) ^ ζ *
      (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * |J x y|) ≤ C)
    (z' : TorusField N') :
    ∀ x, |(J *ᵥ z') x| ≤ max 1 C *
      (1 + (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |z' y|) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  intro x
  have hj (y : TorusSite N') :
      |J x y| ≤ C * (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
    let a := c₀ * torusDist x (scaleSite b y) / b
    have H := hJ x y
    change (b : ℝ) ^ ζ * (Real.exp a * |J x y|) ≤ C at H
    rw [← mul_assoc, mul_comm ((b : ℝ) ^ ζ * Real.exp a)] at H
    have eq : -c₀ * torusDist x (scaleSite b y) / b = -a := by unfold a; ring
    rw [eq, Real.rpow_neg (le_of_lt hb), Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div]
    exact (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hb _) (Real.exp_pos _))).mpr H
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ y, |J x y * z' y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, C * (b : ℝ) ^ (-ζ) *
        (Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |z' y|) := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hj y) (abs_nonneg _)
    _ = C * ((b : ℝ) ^ (-ζ) *
        ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |z' y|) := by
      rw [← mul_sum, mul_assoc]
    _ ≤ _ := by
      have hh : 0 ≤ (b : ℝ) ^ (-ζ) *
        ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |z' y| :=
        mul_nonneg (Real.rpow_nonneg hb.le _) (sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
      exact mul_le_mul (le_max_right 1 C) (le_add_of_nonneg_left zero_le_one) hh (hC.trans (le_max_right _ _))

end Phi44.Proofs
