module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.P1.OU.SectorOrthogonality

/-!
# Finite sums of normalized response observables

The slow observable is the sum of the normalized responses in paper line 4952.
The error in approximating the linear observable is a sum of the nonlinear
responses. Its norm is given by sector orthogonality (paper line 4954).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

private theorem ou_slow_sub_eq (α : ℝ) (hα : α ≠ 0) (Z X : ℂ) :
    (α : ℂ)⁻¹ * Z - X = (α : ℂ)⁻¹ * (Z - (α : ℂ) * X) := by
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα), one_mul]

/-- At fixed radius the squared error of the slow observable is the sum of the
individual squared nonlinear response errors, with coefficients
`c_j / α_j` as in paper line 4954. -/
public theorem ou_slow_response_sq_error
    (hShift : ∀ a : TorusSite N, μ.map (torusShiftField a) = μ)
    (J : Finset (TorusSite N)) (Z : TorusSite N → TorusField N → ℂ)
    (hZ : ∀ j ∈ J, MemLp (Z j) 2 μ) (hX : ∀ j ∈ J, MemLp (wave j) 2 μ)
    (hZs : ∀ j ∈ J, InSector μ j (Z j)) (hXs : ∀ j ∈ J, InSector μ j (wave j))
    (hα : ∀ j ∈ J, responseCoeff μ (wave j) (Z j) ≠ 0) (c : TorusSite N → ℂ) :
    let α := fun j => responseCoeff μ (wave j) (Z j)
    (sqNorm μ (fun φ => (∑ j ∈ J, c j / (α j : ℂ) * Z j φ) -
      ∑ j ∈ J, c j * wave j φ)).toReal =
        ∑ j ∈ J, ‖c j / (α j : ℂ)‖ ^ 2 *
          (sqNorm μ (nonlinearResponse μ (wave j) (Z j))).toReal := by
  let α := fun j => responseCoeff μ (wave j) (Z j)
  let W := fun j => nonlinearResponse μ (wave j) (Z j)
  have hWL (j) (hj : j ∈ J) : MemLp (W j) 2 μ :=
    (hZ j hj).sub ((hX j hj).const_mul (α j : ℂ))
  have hWS (j) (hj : j ∈ J) : InSector μ j (W j) := by
    intro x
    filter_upwards [hZs j hj x, hXs j hj x] with φ h1 h2
    change Z j (torusShiftField x φ) - (α j : ℂ) * wave j (torusShiftField x φ) =
      _ * (Z j φ - (α j : ℂ) * wave j φ)
    rw [h1, h2]
    ring
  change (sqNorm μ (fun φ => (∑ j ∈ J, c j / (α j : ℂ) * Z j φ) -
    ∑ j ∈ J, c j * wave j φ)).toReal = _
  have he (φ : TorusField N) :
      (∑ j ∈ J, c j / (α j : ℂ) * Z j φ) - ∑ j ∈ J, c j * wave j φ =
      ∑ j ∈ J, (c j / (α j : ℂ)) * W j φ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := congrArg (c j * ·) (ou_slow_sub_eq (α j) (hα j hj) (Z j φ) (wave j φ))
    simpa only [mul_sub, ← mul_assoc, ← div_eq_mul_inv, W, α, nonlinearResponse] using h
  simp_rw [he]
  exact ou_sector_sqNorm_sum hShift J W hWL hWS (fun j => c j / (α j : ℂ))

/-- The bound `‖W_j‖ ≤ K r` and `α_j ≥ 1` give the finite-volume
slow-observable approximation with the coefficient sum of paper line 4950. -/
public theorem ou_slow_response_sq_error_le
    (hShift : ∀ a : TorusSite N, μ.map (torusShiftField a) = μ)
    (J : Finset (TorusSite N)) (Z : TorusSite N → TorusField N → ℂ)
    (hZ : ∀ j ∈ J, MemLp (Z j) 2 μ) (hX : ∀ j ∈ J, MemLp (wave j) 2 μ)
    (hZs : ∀ j ∈ J, InSector μ j (Z j)) (hXs : ∀ j ∈ J, InSector μ j (wave j))
    (hα : ∀ j ∈ J, 1 ≤ responseCoeff μ (wave j) (Z j))
    (c : TorusSite N → ℂ) (K r : ℝ)
    (hW : ∀ j ∈ J, sqNorm μ (nonlinearResponse μ (wave j) (Z j)) ≤ ENNReal.ofReal ((K * r) ^ 2)) :
    let α := fun j => responseCoeff μ (wave j) (Z j)
    (sqNorm μ (fun φ => (∑ j ∈ J, c j / (α j : ℂ) * Z j φ) -
      ∑ j ∈ J, c j * wave j φ)).toReal ≤ (K * r) ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  have hp (j) (hj : j ∈ J) : 0 < responseCoeff μ (wave j) (Z j) :=
    zero_lt_one.trans_le (hα j hj)
  dsimp only
  rw [ou_slow_response_sq_error hShift J Z hZ hX hZs hXs (fun j hj => (hp j hj).ne') c,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn : ‖c j / ((responseCoeff μ (wave j) (Z j) : ℝ) : ℂ)‖ ≤ ‖c j‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp j hj).le]
    exact div_le_self (norm_nonneg _) (hα j hj)
  have hWj := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW j hj)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hWj
  rw [mul_comm ((K * r) ^ 2)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2) hWj ENNReal.toReal_nonneg (sq_nonneg _)

end Phi44.Proofs
