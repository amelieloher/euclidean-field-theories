module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Quartic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The two low-order jets of the Wick quartic

The quartic profiles in the first two derivatives of the Wick quartic
at paper line 3700 are contracted against fields and the reference covariance.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

variable {b n N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private theorem quartic_row_variance {X Y : Type*} [Fintype X] [Fintype Y]
    (J : Matrix X Y ℝ) (C : Matrix Y Y ℝ) (φ : Y → ℝ) (u : X) :
    (J *ᵥ φ) u ^ 2 - (J * C * Jᵀ) u u =
      ∑ a, ∑ d, (J u a * J u d) * (φ a * φ d - C a d) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    congr
    · skip
    · rw [Finset.sum_comm]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem quartic_jet_one (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 (quarticPart b n N ν t g) φ ![x] =
      ∑ a, ∑ d, ∑ e, (ν ^ 2 * g * quarticProfile b n N ν t ![x,a,d,e]) *
        φ a * (φ d * φ e - ((3 : ℝ) • refCov b n N ν t) d e) := by
  rw [stepA_quartic_jet]
  let J := condMean b 0 n N ν t
  let C := refCov b n N ν t
  norm_num [Fin.prod_univ_one, Nat.descFactorial]
  change (ν ^ 2 * g / 4) * ∑ u, (4 * (J *ᵥ φ) u ^ 3 -
    6 * (J * C * Jᵀ) u u * 2 * (J *ᵥ φ) u) * J u x = _
  have he (u : TorusSite (b ^ (n - 0) * N)) :
      (4 * (J *ᵥ φ) u ^ 3 - 6 * (J * C * Jᵀ) u u * 2 * (J *ᵥ φ) u) * J u x =
        4 * (J u x * (J *ᵥ φ) u * ((J *ᵥ φ) u ^ 2 - (J * ((3 : ℝ) • C) * Jᵀ) u u)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum (u : TorusSite (b ^ (n - 0) * N)) :
      J u x * (J *ᵥ φ) u * ((J *ᵥ φ) u ^ 2 - (J * ((3 : ℝ) • C) * Jᵀ) u u) =
        ∑ a, ∑ d, ∑ e, J u x * (J u a * φ a) *
          (J u d * J u e * (φ d * φ e - ((3 : ℝ) • C) d e)) := by
    rw [quartic_row_variance]
    change J u x * (∑ a, J u a * φ a) * _ = _
    have hh : J u x * (∑ a, J u a * φ a) = ∑ a, J u x * (J u a * φ a) :=
      Finset.mul_sum _ _ _
    rw [hh, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [he, hsum, Finset.mul_sum]
  simp only [quarticProfile, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => ?_
  change ν ^ 2 * g / 4 * (4 * (J u x * (J u a * φ a) *
    (J u d * J u e * (φ d * φ e - ((3 : ℝ) • C) d e)))) =
      ν ^ 2 * g * (J u x * J u a * J u d * J u e) * φ a * (φ d * φ e - ((3 : ℝ) • C) d e)
  ring

theorem quartic_jet_two (φ : TorusField N) (x y : TorusSite N) :
    derivEntry 2 (quarticPart b n N ν t g) φ ![x,y] =
      3 * ∑ a, ∑ d, (ν ^ 2 * g * quarticProfile b n N ν t ![x,y,a,d]) *
        (φ a * φ d - refCov b n N ν t a d) := by
  rw [stepA_quartic_jet]
  let J := condMean b 0 n N ν t
  let C := refCov b n N ν t
  norm_num [Fin.prod_univ_two, Nat.descFactorial]
  change (ν ^ 2 * g / 4) * ∑ u, (12 * (J *ᵥ φ) u ^ 2 -
    6 * (J * C * Jᵀ) u u * 2) * (J u x * J u y) = _
  have he (u : TorusSite (b ^ (n - 0) * N)) :
      (12 * (J *ᵥ φ) u ^ 2 - 6 * (J * C * Jᵀ) u u * 2) * (J u x * J u y) =
        12 * (J u x * J u y * ((J *ᵥ φ) u ^ 2 - (J * C * Jᵀ) u u)) := by ring
  simp_rw [he, quartic_row_variance, Finset.mul_sum]
  simp only [quarticProfile, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
  change ν ^ 2 * g / 4 * (12 * (J u x * J u y *
    (J u a * J u d * (φ a * φ d - C a d)))) =
      3 * (ν ^ 2 * g * (J u x * J u y * J u a * J u d) * (φ a * φ d - C a d))
  ring

end Phi44.Proofs.Cum
