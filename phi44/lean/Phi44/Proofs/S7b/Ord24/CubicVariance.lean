module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum

/-!
# The quartic coefficient of the variance of a translated cubic

In the Gaussian term of paper lines 1487–1491 the constant cubic
coefficient drops out of the variance. The quartic coefficient is
therefore the variance of the quadratic coefficient of the translation.
-/

open Filter MeasureTheory ProbabilityTheory Finset

namespace Phi44.Proofs.Ord24

/-- The fourth derivative of a cubic family's variance is (4!)
times the variance of its quadratic coefficient when the cubic
coefficient is constant in the sample. -/
public theorem cubicVarianceFourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Fin 3 → Ω → ℝ)
    (hA : ∀ i, MemLp (A i) 2 μ) (d : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => variance
      (fun z => (∑ i : Fin 3, t ^ (i : ℕ) * A i z) + d * t ^ 3) μ) 0 =
      24 * variance (A 2) μ := by
  let C := fun i j => covariance (A i) (A j) μ
  have he (t : ℝ) :
      variance (fun z => (∑ i : Fin 3, t ^ (i : ℕ) * A i z) + d * t ^ 3) μ =
        ∑ i : Fin 3, ∑ j : Fin 3, C i j * t ^ ((i : ℕ) + (j : ℕ)) := by
    let B := fun i : Fin 3 => fun z => t ^ (i : ℕ) * A i z
    let S := fun z => ∑ i, B i z
    have hB (i : Fin 3) : MemLp (B i) 2 μ := (hA i).const_mul _
    have hS : MemLp S 2 μ := memLp_finsetSum _ (fun i _ => hB i)
    have hS₁ : Integrable S μ := hS.integrable (by norm_num)
    have hSc : MemLp (fun z => S z + d * t ^ 3) 2 μ := hS.add (memLp_const _)
    change variance (fun z => S z + d * t ^ 3) μ = _
    rw [← covariance_self hSc.aemeasurable, covariance_add_const_left _ (d * t ^ 3),
      covariance_add_const_right hS₁, covariance_fun_sum_fun_sum hB hB]
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold C B
      rw [covariance_const_mul_left, covariance_const_mul_right, pow_add]
      ring
    · exact hS₁
  simp_rw [he]
  have hdiff (i j : Fin 3) : ContDiff ℝ 4 (fun t : ℝ => C i j * t ^ ((i : ℕ) + (j : ℕ))) :=
    contDiff_const.mul (contDiff_id.pow _)
  rw [iteratedDeriv_fun_sum (fun i _ => (ContDiff.sum fun j _ => hdiff i j).contDiffAt)]
  simp_rw [iteratedDeriv_fun_sum (fun j _ => (hdiff _ j).contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  have hlast (i j : Fin 3) : (4 : ℕ) = (i : ℕ) + (j : ℕ) ↔ i = 2 ∧ j = 2 := by
    constructor
    · intro heq
      constructor <;> apply Fin.ext <;> simp only [Fin.val_two] <;> omega
    · rintro ⟨rfl, rfl⟩
      decide
  simp only [hlast]
  simp_rw [Fin.sum_univ_succ]
  norm_num [C, covariance_self (hA 2).aemeasurable]
  exact mul_comm _ _

end Phi44.Proofs.Ord24
