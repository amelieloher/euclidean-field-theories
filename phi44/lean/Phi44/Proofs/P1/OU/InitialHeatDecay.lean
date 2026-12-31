module

public import Phi44.Proofs.P1.OU.BackwardHeatBudget
public import Phi44.Proofs.P1.OU.SectorOrthogonality
import Phi44.Proofs.P1.OU.ResponseSector
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Exponential decay of the initial heat term

There is no observation before the first right endpoint. A positive
lower bound on the rates makes the initial coefficient budget decay
exponentially with the gap to that endpoint.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- Each heat coefficient factors across the gap before the first
observation. -/
public theorem ou_heat_initial_factor (t : ℕ → ℝ) (K : ℕ)
    (d : ℝ) (c : ℕ → ℂ) :
    ouHeatPiece t K d c 0 (t 0) =
      Real.exp (-d * (t 1 - t 0)) • ouHeatPiece t K d c 0 (t 1) := by
  unfold ouHeatPiece
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- The coefficient budget gains the square of the exponential from
the slowest heat rate. -/
public theorem ou_initial_heat_budget {ι : Type*} (J : Finset ι) (K : ℕ)
    (t : ℕ → ℝ) (ht : Monotone t) (d : ι → ℝ) {dmin Q R : ℝ}
    (hd : ∀ i ∈ J, dmin ≤ d i) (c : ℕ → ι → ℂ)
    (hQ : R ^ 2 * ∑ i ∈ J, ‖ouHeatPiece t K (d i) (fun j => c j i) 0 (t 1)‖ ^ 2 ≤ Q ^ 2) :
    R ^ 2 * ∑ i ∈ J, ‖ouHeatPiece t K (d i) (fun j => c j i) 0 (t 0)‖ ^ 2 ≤
      (Real.exp (-dmin * (t 1 - t 0)) * Q) ^ 2 := by
  let e := Real.exp (-dmin * (t 1 - t 0))
  calc
    _ ≤ R ^ 2 * ∑ i ∈ J, e ^ 2 * ‖ouHeatPiece t K (d i) (fun j => c j i) 0 (t 1)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
      rw [ou_heat_initial_factor, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have h := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hd i hi)) (sub_nonneg.mpr (ht (show (0 : ℕ) ≤ 1 by decide))))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h 2) (sq_nonneg _)
    _ = e ^ 2 * (R ^ 2 * ∑ i ∈ J, ‖ouHeatPiece t K (d i) (fun j => c j i) 0 (t 1)‖ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)

variable {L : ℕ} [NeZero L]

/-- At fixed volume the spectral variance bound controls every spin-wave
test on the supported momenta. -/
public theorem ou_annular_wave_norm_le
    (μ : Measure (TorusField L)) (hShift : ∀ a : TorusSite L, μ.map (torusShiftField a) = μ)
    (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (hWave : ∀ j ∈ J, MemLp (wave j) 2 μ) {B Q R : ℝ} (hB : 0 ≤ B)
    (hVar : ∀ j ∈ J, (sqNorm μ (wave j)).toReal ≤ B ^ 2 * R ^ 2)
    (hQ : R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 ≤ Q ^ 2) (hQ₀ : 0 ≤ Q) :
    lpNorm (fun z => ∑ j ∈ J, c j * wave j z) 2 μ ≤ B * Q := by
  let W := fun z => ∑ j ∈ J, c j * wave j z
  have hw : MemLp W 2 μ := memLp_finsetSum _ fun j hj => (hWave j hj).const_mul _
  have he : lpNorm W 2 μ ^ 2 = (sqNorm μ W).toReal := by
    rw [← toReal_eLpNorm, ← ENNReal.toReal_pow]
    congr 1
    unfold sqNorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hw.aestronglyMeasurable,
      ← ENNReal.rpow_natCast]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hB hQ₀)).mp
  rw [he, mul_pow, show W = _ from rfl, ou_sector_sqNorm_sum hShift J wave hWave
    (fun j _ => ou_wave_in_sector μ j)]
  calc
    _ ≤ ∑ j ∈ J, ‖c j‖ ^ 2 * (B ^ 2 * R ^ 2) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hVar j hj) (sq_nonneg _)
    _ = B ^ 2 * (R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2) := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)

end Phi44.Proofs
