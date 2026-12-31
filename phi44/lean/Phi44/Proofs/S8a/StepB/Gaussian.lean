module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord5.GaussianMean

/-!
# Growing envelopes under the Gaussian reference

The Gaussian diagonal bound controls the growth factor in the envelope,
uniformly in the volume. This gives existence of the higher averages in
Step 3 (paper lines 2070–2074).
-/

open MeasureTheory
open scoped MatrixOrder

namespace Phi44.Proofs.StepB

variable {b m N : ℕ} [NeZero b] [NeZero N]

/-- Integrating the growing envelope removes its growth factor while
preserving the entire spatial rate. -/
private theorem stepB_refGrowth_integral {ν t r B : ℝ} (hr : 0 < r)
    (hC : (refCov b m N ν t).PosDef) (hB : ∀ u, refCov b m N ν t u u ≤ B)
    {k : ℕ} (xs : Fin k → TorusSite N) :
    Integrable (envGrowth r 1 xs) (refLaw b m N ν t) ∧
    (∫ φ, envGrowth r 1 xs φ ∂refLaw b m N ν t) ≤
      (2 * Real.exp (B / 2) * convexExpMass r) * env r 1 xs := by
  let μ := refLaw b m N ν t
  let Q : ℝ := 2 * Real.exp (B / 2)
  let a (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
  let w (z u : TorusSite N) := Real.exp (-r * torusDist z u)
  have he (u : TorusSite N) : Integrable (fun φ => Real.exp |φ u|) μ ∧
      (∫ φ, Real.exp |φ u| ∂μ) ≤ Q := by
    simpa only [refLaw, WithLp.toLp_zero, Pi.zero_apply, abs_zero, Real.exp_zero, mul_one, μ, Q]
      using ordFive_gaussian_abs_exp 0 (refCov b m N ν t) hC.posSemidef u (hB u)
  have hz (z : TorusSite N) (u : TorusSite N) :
      Integrable (fun φ => w z u * Real.exp |φ u|) μ := (he u).1.const_mul _
  have hs (z : TorusSite N) :
      Integrable (fun φ => ∑ u, w z u * Real.exp |φ u|) μ :=
    integrable_finsetSum _ (fun u _ => hz z u)
  have hg : envGrowth r 1 xs = fun φ => ∑ z, a z * ∑ u, w z u * Real.exp |φ u| := by
    funext φ
    simp only [envGrowth, Pi.one_apply, one_mul, Real.exp_add, a, w]
  rw [hg]
  refine ⟨integrable_finsetSum _ (fun z _ => (hs z).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun z _ => (hs z).const_mul _)]
  simp only [env, Pi.one_apply, one_mul]
  change (∑ z, ∫ φ, a z * (∑ u, w z u * Real.exp |φ u|) ∂μ) ≤
    Q * convexExpMass r * ∑ z, a z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun u _ => hz z u)]
  calc
    _ ≤ a z * ∑ u, w z u * Q := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (Real.exp_nonneg _)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he u).2 (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm (Q * convexExpMass r)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) (by positivity)

/-- An entrywise growth bound gives both existence and the quantitative
bound on each reference average of the derivative. -/
public theorem stepB_refAvgDeriv_le {ν t r B A : ℝ} (hr : 0 < r)
    (hC : (refCov b m N ν t).PosDef) (hB : ∀ u, refCov b m N ν t u u ≤ B)
    (hA : 0 ≤ A) {k : ℕ} {F : TorusField N → ℝ}
    (hF : ContDiff ℝ k F) (hderiv : DerivBound r k F A) (xs : Fin k → TorusSite N) :
    Integrable (fun φ => derivEntry k F φ xs) (refLaw b m N ν t) ∧
      |∫ φ, derivEntry k F φ xs ∂refLaw b m N ν t| ≤
        A * (2 * Real.exp (B / 2) * convexExpMass r) * env r 1 xs := by
  have hc : Continuous (fun φ => derivEntry k F φ xs) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (xs i) 1)).continuous.comp
      (hF.continuous_iteratedFDeriv le_rfl)
  obtain ⟨hi, hI⟩ := stepB_refGrowth_integral hr hC hB xs
  have hdom : Integrable (fun φ => A * envGrowth r 1 xs φ) (refLaw b m N ν t) := hi.const_mul _
  have hfi : Integrable (fun φ => derivEntry k F φ xs) (refLaw b m N ν t) :=
    hdom.mono' hc.aestronglyMeasurable <| Filter.Eventually.of_forall fun φ => by
      simpa only [Real.norm_eq_abs] using hderiv φ xs
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ φ, |derivEntry k F φ xs| ∂refLaw b m N ν t := abs_integral_le_integral_abs
    _ ≤ ∫ φ, A * envGrowth r 1 xs φ ∂refLaw b m N ν t :=
      integral_mono hfi.abs hdom fun φ => hderiv φ xs
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hI hA

end Phi44.Proofs.StepB
