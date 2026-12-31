module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Ord5.Algebra
import Mathlib.Probability.Moments.Covariance

/-!
# Gaussian covariance of two block observations

The Gaussian part of e.even at order two (paper lines 1469–1473)
is the covariance transported by the block average.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix NNReal ENNReal

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At Gaussian precision `S⁻¹`, the covariance of the block
observations is `T S Tᵀ`. -/
public theorem gaussianObservationTwo (hgauss : GaussianCumulants.Stmt)
    (m : TorusField (b * N)) (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (hS : S.PosSemidef)
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp))
    (ys : Fin 2 → TorusSite N) :
    jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
      (fun i z => (blockAvg b N *ᵥ z) (ys i)) =
      (blockAvg b N * S * (blockAvg b N)ᵀ) (ys 0) (ys 1) := by
  let μ := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
  let T := blockAvg b N
  let X := TorusSite (b * N)
  let A (i : Fin 2) (x : X) := fun z : TorusField (b * N) => T (ys i) x * z x
  have hm (x : X) : MemLp (fun z : TorusField (b * N) => z x) 2 μ := by
    have hg : HasExpGrowth (fun z : TorusField (b * N) => z x) := by
      refine ⟨continuous_apply _, 1, 1, ?_⟩
      intro z
      simp only [one_mul]
      exact ((norm_le_pi_norm z x).trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
    have htwo : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
    rw [← htwo]
    exact ordFive_memLp hMom hg (2 : ℝ≥0)
  have hA (i : Fin 2) (x : X) : MemLp (A i x) 2 μ := (hm x).const_mul _
  have hsum (i : Fin 2) : MemLp (fun z => ∑ x, A i x z) 2 μ :=
    memLp_finsetSum _ (fun x _ => hA i x)
  have hCov (x y : X) : covariance (fun z : TorusField (b * N) => z x) (fun z => z y) μ = S x y := by
    rw [covariance_eq_sub (hm x) (hm y)]
    have hh := (hgauss X m S hS).2.2.1 ![x, y]
    rw [jointCumulant_fin_two] at hh
    change (∫ z, z x * z y ∂μ) - (∫ z, z x ∂μ) * (∫ z, z y ∂μ) = S x y
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hh
  change jointCumulant μ (fun i z => ∑ x, A i x z) = (T * S * Tᵀ) (ys 0) (ys 1)
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  rw [jointCumulant_fin_two]
  change (∫ z, ((fun z => ∑ x, A 0 x z) * (fun z => ∑ x, A 1 x z)) z ∂μ) -
      (∫ z, ∑ x, A 0 x z ∂μ) * (∫ z, ∑ x, A 1 x z ∂μ) = _
  rw [← covariance_eq_sub (hsum 0) (hsum 1), covariance_fun_sum_fun_sum (hA 0) (hA 1)]
  simp_rw [A, covariance_const_mul_left, covariance_const_mul_right, hCov]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

end Phi44.Proofs.Ord24
