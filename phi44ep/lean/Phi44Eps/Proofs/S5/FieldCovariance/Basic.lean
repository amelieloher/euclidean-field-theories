module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative

/-!
# Covariances of linear functions of the spins

Paper `paper/phi44eps.tex`, lines 907–930. The spins of a finite ferromagnet are square integrable, and the covariance of two linear functions of them is a double sum over
the covariance matrix. The three files of this folder for Lemma 5.5(ii)–(iv) use these facts.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FieldCovariance

variable {X : Type*}

/-- The covariance of two linear functions is the bilinear form of the covariance matrix. -/
theorem covariance_linearSum {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] (hμ : ∀ x, MemLp (fun φ : X → ℝ => φ x) 2 μ) (s t : Finset X)
    (f k : X → ℝ) : cov[linearSum s f, linearSum t k; μ] = ∑ x ∈ s, ∑ y ∈ t, f x * fieldCov μ x y * k y := by
  unfold linearSum
  rw [covariance_fun_sum_fun_sum' (fun x _ => (hμ x).const_mul (f x)) fun y _ => (hμ y).const_mul (k y)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
  ring

variable [Fintype X]

theorem expBounded_apply (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

/-- Every spin of a finite ferromagnet is square integrable. -/
theorem memLp_apply {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    MemLp (fun φ : X → ℝ => φ x) 2 (ferroLaw g b J h) := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).mpr ?_
  refine (integrable_ferroLaw hg b J h ((continuous_apply x).mul (continuous_apply x))
    (expBounded_mul (expBounded_apply x) (expBounded_apply x))).congr (ae_of_all _ fun φ => ?_)
  exact (sq (φ x)).symm

end Phi44Eps.Proofs.FieldCovariance
