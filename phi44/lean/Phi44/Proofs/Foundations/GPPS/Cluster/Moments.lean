module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents

/-! # The even-moment ratio in GPPS Proposition 5.9

The reference law uses the single-site potential of phi44.tex, line 2701.
The comparison is the moment ratio used in GPPS (5.12).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

private theorem reference_zero_mass (g lam : ℝ) : singleLaw g lam {0} = 0 := by
  rw [singleLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton _)]
  rw [Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ)), lintegral_zero_measure, smul_zero]

/-- The even moments of the reference law are positive. -/
public theorem even_moment_pos {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (h : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam)) (k : ℕ) :
    0 < singleMoment g lam (2 * k) := by
  refine (integral_pos_iff_support_of_nonneg (fun s => (even_two_mul k).pow_nonneg s)
    (h (2 * k))).2 ?_
  have hsub : ({0} : Set ℝ)ᶜ ⊆ Function.support (fun s : ℝ => s ^ (2 * k)) := by
    intro s hs
    exact pow_ne_zero _ (by simpa using hs)
  have hm : (singleLaw g lam) ({0} : Set ℝ)ᶜ = 1 := by
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), reference_zero_mass,
      tsub_zero, measure_univ]
  exact (by rw [hm]; exact zero_lt_one : 0 < (singleLaw g lam) ({0} : Set ℝ)ᶜ).trans_le
    (measure_mono hsub)

private theorem even_moment_log_convex {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (h : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam)) (k : ℕ) :
    singleMoment g lam (2 * (k + 1)) ^ 2 ≤
      singleMoment g lam (2 * k) * singleMoment g lam (2 * (k + 2)) := by
  let μ := singleLaw g lam
  let a := singleMoment g lam (2 * (k + 1))
  let b := singleMoment g lam (2 * (k + 2))
  have hb : 0 < b := even_moment_pos h (k + 2)
  have he (s : ℝ) : b ^ 2 * s ^ (2 * k) + (-2 * b * a) * s ^ (2 * (k + 1)) +
      a ^ 2 * s ^ (2 * (k + 2)) = (b * s ^ k - a * s ^ (k + 2)) ^ 2 := by
    simp only [pow_add, pow_two, pow_mul]
    ring
  have hpos : 0 ≤ ∫ s, b ^ 2 * s ^ (2 * k) + (-2 * b * a) * s ^ (2 * (k + 1)) +
      a ^ 2 * s ^ (2 * (k + 2)) ∂μ :=
    integral_nonneg fun s => he s ▸ sq_nonneg _
  have h₀ : Integrable (fun s : ℝ => b ^ 2 * s ^ (2 * k)) μ := (h _).const_mul _
  have h₁ : Integrable (fun s : ℝ => (-2 * b * a) * s ^ (2 * (k + 1))) μ :=
    (h _).const_mul _
  have h₂ : Integrable (fun s : ℝ => a ^ 2 * s ^ (2 * (k + 2))) μ := (h _).const_mul _
  have hsum := integral_add (h₀.add h₁) h₂
  change (∫ s, b ^ 2 * s ^ (2 * k) + (-2 * b * a) * s ^ (2 * (k + 1)) +
    a ^ 2 * s ^ (2 * (k + 2)) ∂μ) = _ at hsum
  rw [hsum] at hpos
  have hadd := integral_add h₀ h₁
  change (∫ s, ((fun t : ℝ => b ^ 2 * t ^ (2 * k)) +
    fun t : ℝ => (-2 * b * a) * t ^ (2 * (k + 1))) s ∂μ) = _ at hadd
  rw [hadd] at hpos
  simp only [integral_const_mul] at hpos
  change 0 ≤ b ^ 2 * singleMoment g lam (2 * k) + (-2 * b * a) * a + a ^ 2 * b at hpos
  change a ^ 2 ≤ singleMoment g lam (2 * k) * b
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hb
  nlinarith only [hpos]

/-- Every successive even-moment ratio is at least the second moment. -/
public theorem even_moment_step {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (h : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam)) (k : ℕ) :
    singleMoment g lam 2 * singleMoment g lam (2 * k) ≤ singleMoment g lam (2 * (k + 1)) := by
  induction k with
  | zero => simp [singleMoment]
  | succ k ih =>
    have hp := even_moment_pos h (k + 1)
    have hq := even_moment_pos h k
    have hc := even_moment_log_convex h k
    change singleMoment g lam 2 * singleMoment g lam (2 * (k + 1)) ≤
      singleMoment g lam (2 * (k + 2))
    refine le_of_mul_le_mul_left ?_ hq
    calc
      singleMoment g lam (2 * k) *
          (singleMoment g lam 2 * singleMoment g lam (2 * (k + 1))) =
        (singleMoment g lam 2 * singleMoment g lam (2 * k)) *
          singleMoment g lam (2 * (k + 1)) := by ring
      _ ≤ singleMoment g lam (2 * (k + 1)) ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right ih hp.le
      _ ≤ _ := hc

end Phi44.Proofs.GPPSCluster
