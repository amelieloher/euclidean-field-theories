module

public import Phi44.Proofs.S12.Metric.Induction
public import Phi44.Proofs.S12.Metric.MeanStep
import Phi44.Proofs.S12.Metric.FieldVariation
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# The zero-field form at the terminal level

The zero-field form differs from its mean by a Schur-summable
kernel. Together with the mean comparison this gives the
zero-field inequality in paper line 4021.
-/

open Filter MeasureTheory Matrix Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]

/-- Passing from the mean to the value at zero adds a multiple
of the identity with a coefficient of order the local coupling. -/
public theorem metric_zero_form_bound (hSchur : SchurTest.Stmt)
    {b r C gj gi a R L E : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hC : 0 ≤ C) (hgj : 0 ≤ gj) (hE : 0 ≤ E)
    (hcompar : gj ≤ R * gi) (hsum : a ≤ L * gi) (hsmall : C ^ 3 * a ≤ 1)
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hQ : TransferInduction μ Q b r C gj a)
    (hDiff : ∀ x y, Differentiable ℝ (fun φ => Q φ x y))
    (hExp : ∀ x : TorusSite N, Integrable (fun φ => exp |φ x|) μ)
    (hMoment : ∀ x : TorusSite N, ∫ φ, exp |φ x| ∂μ ≤ E) :
    let A := C ^ 3 * L +
      (2 * convexExpMass r * C ^ 2 * R) * (E * convexExpMass r * convexExpMass (r / 2)) *
        coerciveExpMass (r / 2)
    FormLE (Q 0) ((1 + A * gi) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) +
      (2 * b) • (-laplacian N)) := by
  intro A
  let d := (2 * convexExpMass r * C ^ 2 * gj) * (E * convexExpMass r * convexExpMass (r / 2))
  let P := Matrix.of fun x y : TorusSite N => d * exp (-(r / 2) * torusDist x y)
  let B := d * coerciveExpMass (r / 2)
  have he := (convexExpMass_pos hr).le
  have he' := (convexExpMass_pos (half_pos hr)).le
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hB : 0 ≤ B := mul_nonneg hd (coerciveExpMass_pos (half_pos hr)).le
  have hP : MetricSchurBound P B := by
    refine ⟨hB, fun _ _ => mul_nonneg hd (exp_nonneg _), fun x => ?_, fun y => ?_⟩
    · simp only [P, B, Matrix.of_apply, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (half_pos hr) x) hd
    · simp only [P, B, Matrix.of_apply, ← mul_sum]
      simp_rw [coercive_dist_comm _ y]
      exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (half_pos hr) y) hd
  have hdiff (x y) : |(Q 0 - metric_mean_form μ Q) x y| ≤ P x y := by
    have hh := transfer_field_variation_mean hr (mul_nonneg (sq_nonneg C) hgj) x y
      (fun φ => Q φ x y) (hDiff x y) (fun φ u => hQ.partial_bound φ u x y) μ hExp hMoment
    simp only [Matrix.sub_apply, metric_mean_form, Matrix.of_apply, abs_sub_comm (Q 0 x y), P, d]
    exact hh.2.trans_eq (by ring)
  intro v
  let n := ∑ x, v x ^ 2
  let ℓ := v ⬝ᵥ (-laplacian N *ᵥ v)
  have hn : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : v ⬝ᵥ v = n := by simp only [n, dotProduct, sq]
  have hℓ : 0 ≤ ℓ := by
    change 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v)
    rw [convex_laplacian_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hz := metric_bilinear_of_majorant hSchur hP hdiff v v
  rw [mul_assoc, mul_self_sqrt hn] at hz
  have hz' := (le_abs_self _).trans hz
  have hm := hQ.form_bound v
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, one_mulVec, hn'] at hz' hm ⊢
  have hB' : B ≤
      ((2 * convexExpMass r * C ^ 2 * R) * (E * convexExpMass r * convexExpMass (r / 2)) *
        coerciveExpMass (r / 2)) * gi := by
    have he'' := (coerciveExpMass_pos (half_pos hr)).le
    have hh := mul_le_mul_of_nonneg_left hcompar
      (show 0 ≤ 2 * convexExpMass r * C ^ 2 *
        (E * convexExpMass r * convexExpMass (r / 2)) * coerciveExpMass (r / 2) by positivity)
    dsimp only [B, d]
    nlinarith only [hh]
  change v ⬝ᵥ (Q 0 *ᵥ v) ≤ (1 + A * gi) * n + 2 * b * ℓ
  change v ⬝ᵥ metric_mean_form μ Q *ᵥ v ≤ (1 + C ^ 3 * a) * (n + b * ℓ) at hm
  dsimp only [A]
  nlinarith only [hm, hz', mul_le_mul_of_nonneg_right hB' hn,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (pow_nonneg hC 3)) hn,
    mul_le_mul_of_nonneg_right hsmall (mul_nonneg hb hℓ)]

end Phi44.Proofs
