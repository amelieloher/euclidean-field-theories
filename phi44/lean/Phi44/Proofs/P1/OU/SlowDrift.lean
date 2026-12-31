module

public import Phi44.Statements.S12.ResponseIdentities
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.SectorOrthogonality

/-!
# Drift error of the finite slow sum

The generator identity splits the drift error into a Fourier multiplier
error and a sum of nonlinear responses. Both sums can be bounded using
the sector orthogonality at paper lines 4954–4958.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem ou_lpNorm_sq_eq {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (hF : MemLp F 2 μ) : lpNorm F 2 μ ^ 2 = (sqNorm μ F).toReal := by
  rw [← toReal_eLpNorm, ← ENNReal.toReal_pow]
  congr 1
  unfold sqNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable,
    ← ENNReal.rpow_natCast]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- At fixed volume the spectral multiplier and nonlinear response errors
bound the norm of the drift error in line 4956. Here `κ j` is the proposed
positive Fourier multiplier of the negative limiting generator. -/
public theorem ou_slow_drift_le (mass g : ℝ)
    (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (Z : TorusSite L → TorusField L → ℂ) (κ : TorusSite L → ℝ)
    (R r B K : ℝ) (hr : 0 < r) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    let μ := torusGibbs L mass g
    let X := fun j : TorusSite L => wave j
    let α := fun j => responseCoeff μ (X j) (Z j)
    let W := fun j => nonlinearResponse μ (X j) (Z j)
    let n := fun j => (sqNorm μ (X j)).toReal
    let gen := fun j φ => -((n j)⁻¹ : ℝ) * (X j φ) + ((r ^ 2)⁻¹ : ℝ) * W j φ
    (∀ a : TorusSite L, μ.map (torusShiftField a) = μ) →
    (∀ j ∈ J, MemLp (X j) 2 μ ∧ MemLp (Z j) 2 μ) →
    (∀ j ∈ J, InSector μ j (X j) ∧ InSector μ j (Z j)) →
    (∀ j ∈ J, 1 ≤ α j) →
    (∀ j ∈ J, (κ j - R ^ 2 * (n j)⁻¹ / α j) ^ 2 * n j ≤ B ^ 2) →
    (∀ j ∈ J, sqNorm μ (W j) ≤ ENNReal.ofReal ((K * r) ^ 2)) →
    lpNorm (fun φ => ∑ j ∈ J, c j *
      (((R ^ 2 : ℝ) : ℂ) * gen j φ / (α j : ℂ) + (κ j : ℂ) * X j φ)) 2 μ ≤
      (B + R ^ 2 / r * K) * Real.sqrt (∑ j ∈ J, ‖c j‖ ^ 2) := by
  intro μ X α W n gen hShift hLp hS hα hMultiplier hWeak
  let d := fun j => κ j - R ^ 2 * (n j)⁻¹ / α j
  let P := fun φ => ∑ j ∈ J, (c j * (d j : ℂ)) * X j φ
  let Q := fun φ => ∑ j ∈ J, (c j / (α j : ℂ)) * W j φ
  let C := ∑ j ∈ J, ‖c j‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW (j : TorusSite L) (hj : j ∈ J) : MemLp (W j) 2 μ :=
    (hLp j hj).2.sub ((hLp j hj).1.const_mul (α j : ℂ))
  have hWS (j : TorusSite L) (hj : j ∈ J) : InSector μ j (W j) := by
    intro x
    filter_upwards [(hS j hj).1 x, (hS j hj).2 x] with φ hX hZ
    change Z j (torusShiftField x φ) - (α j : ℂ) * X j (torusShiftField x φ) =
      _ * (Z j φ - (α j : ℂ) * X j φ)
    rw [hX, hZ]
    ring
  have hPL : MemLp P 2 μ := memLp_finsetSum J (fun j hj => (hLp j hj).1.const_mul _)
  have hQL : MemLp Q 2 μ := memLp_finsetSum J (fun j hj => (hW j hj).const_mul _)
  have hP : lpNorm P 2 μ ≤ B * Real.sqrt C := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [ou_lpNorm_sq_eq hPL, mul_pow, Real.sq_sqrt hC]
    change (sqNorm μ (fun φ => ∑ j ∈ J, (c j * (d j : ℂ)) * X j φ)).toReal ≤ B ^ 2 * C
    rw [ou_sector_sqNorm_sum hShift J X (fun j hj => (hLp j hj).1)
      (fun j hj => (hS j hj).1), show C = _ from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc, mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (hMultiplier j hj) (sq_nonneg _)
  have hQ : lpNorm Q 2 μ ≤ (K * r) * Real.sqrt C := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [ou_lpNorm_sq_eq hQL, mul_pow, Real.sq_sqrt hC]
    change (sqNorm μ (fun φ => ∑ j ∈ J, (c j / (α j : ℂ)) * W j φ)).toReal ≤ (K * r) ^ 2 * C
    rw [ou_sector_sqNorm_sum hShift J W hW hWS, show C = _ from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hαpos : 0 < α j := zero_lt_one.trans_le (hα j hj)
    have hcoef : ‖c j / (α j : ℂ)‖ ≤ ‖c j‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos]
      exact div_le_self (norm_nonneg _) (hα j hj)
    have hWj := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hWeak j hj)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hWj
    rw [mul_comm ((K * r) ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcoef 2)
      hWj ENNReal.toReal_nonneg (sq_nonneg _)
  have he (φ : TorusField L) :
      (∑ j ∈ J, c j * (((R ^ 2 : ℝ) : ℂ) * gen j φ / (α j : ℂ) + (κ j : ℂ) * X j φ)) =
        P φ + ((R ^ 2 * (r ^ 2)⁻¹ : ℝ) : ℂ) * Q φ := by
    dsimp only [P, Q]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [gen, d]
    push_cast
    ring
  simp_rw [he]
  change lpNorm (P + ((R ^ 2 * (r ^ 2)⁻¹ : ℝ) : ℂ) • Q) 2 μ ≤ _
  refine (lpNorm_add_le hPL (by norm_num)).trans ?_
  rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hRr : R ^ 2 * (r ^ 2)⁻¹ * (K * r) = R ^ 2 / r * K := by field_simp [hr.ne']
  calc
    _ ≤ B * Real.sqrt C + (R ^ 2 * (r ^ 2)⁻¹) * ((K * r) * Real.sqrt C) :=
      add_le_add hP (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ = _ := by rw [← mul_assoc, hRr, ← add_mul]

end Phi44.Proofs
