module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord5.GaussianMean

/-! # Integrable growing envelopes under the reference law -/

open Finset MeasureTheory Real

namespace Phi44.Proofs

variable {b m N k : ℕ} [NeZero b] [NeZero N] {ν t r B : ℝ}

/-- The growth factors in the error estimates of the one-step theorem can be
integrated uniformly using a bound on the diagonal covariance. -/
public theorem stepC_average_envelope (hr : 0 < r)
    (hC : (refCov b m N ν t).PosDef) (hB : ∀ x, refCov b m N ν t x x ≤ B)
    (xs : Fin k → TorusSite N) :
    Integrable (fun φ => envGrowth r 1 xs φ) (refLaw b m N ν t) ∧
    (∫ φ, envGrowth r 1 xs φ ∂refLaw b m N ν t) ≤
      (2 * exp (B / 2) * convexExpMass r) * env r 1 xs := by
  let μ := refLaw b m N ν t
  let p (x : TorusSite N) := exp (-r * ∑ i, torusDist x (xs i))
  let q (x z : TorusSite N) := exp (-r * torusDist x z)
  have he (z : TorusSite N) :
      Integrable (fun φ : TorusField N => exp |φ z|) μ ∧
      (∫ φ : TorusField N, exp |φ z| ∂μ) ≤ 2 * exp (B / 2) := by
    simpa [μ, refLaw] using
      ordFive_gaussian_abs_exp (0 : TorusField N) (refCov b m N ν t) hC.posSemidef z (hB z)
  have hg (φ : TorusField N) :
      envGrowth r 1 xs φ = ∑ x, p x * ∑ z, q x z * exp |φ z| := by
    simp only [envGrowth, Pi.one_apply, one_mul, p, q, exp_add]
  have hi (x : TorusSite N) : Integrable (fun φ : TorusField N =>
      p x * ∑ z, q x z * exp |φ z|) μ :=
    (integrable_finsetSum _ (fun z _ => (he z).1.const_mul (q x z))).const_mul (p x)
  simp_rw [hg]
  refine ⟨integrable_finsetSum _ (fun x _ => hi x), ?_⟩
  rw [integral_finsetSum _ (fun x _ => hi x)]
  have hs (x : TorusSite N) :
      (∫ φ : TorusField N, p x * ∑ z, q x z * exp |φ z| ∂μ) ≤
        p x * (2 * exp (B / 2) * convexExpMass r) := by
    rw [integral_const_mul,
      integral_finsetSum _ (fun z _ => (he z).1.const_mul (q x z))]
    refine mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
    calc
      _ ≤ ∑ z, q x z * (2 * exp (B / 2)) := by
        apply sum_le_sum
        intro z _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (he z).2 (exp_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, mul_comm (2 * exp (B / 2))]
        exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr x) (by positivity)
  calc
    _ ≤ ∑ x, p x * (2 * exp (B / 2) * convexExpMass r) :=
      sum_le_sum fun x _ => hs x
    _ = _ := by rw [← sum_mul, mul_comm]; simp only [env, Pi.one_apply, one_mul, p]

end Phi44.Proofs
