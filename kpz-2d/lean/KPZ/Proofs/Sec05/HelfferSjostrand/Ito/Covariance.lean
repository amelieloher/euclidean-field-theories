module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Centering and covariance contraction in the expectation formula for (2.4)
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.Foundations.ItoMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
local notation "V" => Fin m → ℝ

private theorem basis_expansion (v : V) :
    (∑ i, v i • (Pi.single i (1 : ℝ) : V)) = v := by
  exact (pi_eq_sum_univ' v).symm

private theorem linear_expansion (L : V →L[ℝ] ℝ) (v : V) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [← basis_expansion v]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The linear noise term has zero expectation. -/
public theorem centered_integral {G X : Ω → V} {A : V → V →L[ℝ] ℝ}
    (hG : Measurable G) (hX : Measurable X) (hA : Continuous A) (hind : IndepFun G X P)
    (hz : ∀ i, ∫ ω, G ω i ∂P = 0)
    (hi : ∀ i, Integrable (fun ω => G ω i * A (X ω) (Pi.single i 1)) P) :
    (∫ ω, A (X ω) (G ω) ∂P) = 0 := by
  simp_rw [linear_expansion _ (G _)]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  have h₁ : Measurable (fun v : V => v i) := measurable_pi_apply i
  have h₂ : Measurable (fun v => A v (Pi.single i 1)) :=
    (hA.clm_apply continuous_const).measurable
  have he := (hind.comp h₁ h₂).integral_fun_mul_eq_mul_integral
    (h₁.comp hG).aestronglyMeasurable (h₂.comp hX).aestronglyMeasurable
  dsimp only [Function.comp_def] at he
  rw [he, hz, zero_mul]

/-- The quadratic noise term contracts the Hessian with the covariance matrix. -/
public theorem covariance_integral {G X : Ω → V} {ψ : V → ℝ} {a : ℝ}
    {S : Fin m → Fin m → ℝ}
    (hG : Measurable G) (hX : Measurable X) (hψ : ContDiff ℝ 3 ψ) (hind : IndepFun G X P)
    (hc : ∀ i j, ∫ ω, G ω i * G ω j ∂P = a * S i j)
    (hi : ∀ i j, Integrable (fun ω => (G ω i * G ω j) *
      iteratedFDeriv ℝ 2 ψ (X ω) ![Pi.single i 1, Pi.single j 1]) P)
    (hj : ∀ i j, Integrable (fun ω =>
      iteratedFDeriv ℝ 2 ψ (X ω) ![Pi.single i 1, Pi.single j 1]) P) :
    (∫ ω, iteratedFDeriv ℝ 2 ψ (X ω) ![G ω, G ω] ∂P) =
      a * ∫ ω, ∑ i, ∑ j, S i j *
        iteratedFDeriv ℝ 2 ψ (X ω) ![Pi.single i 1, Pi.single j 1] ∂P := by
  have hex (x v : V) :
      iteratedFDeriv ℝ 2 ψ x ![v, v] = ∑ i, ∑ j, (v i * v j) *
        iteratedFDeriv ℝ 2 ψ x ![Pi.single i 1, Pi.single j 1] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he := linear_expansion ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (fderiv ℝ (fderiv ℝ ψ) x)) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [linear_expansion (v := v), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hex _ (G _)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hj i j).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),
    integral_finsetSum _ (fun j _ => (hj i j).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ : Measurable (fun v : V => v i * v j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have h₂ : Measurable (fun v => iteratedFDeriv ℝ 2 ψ v ![Pi.single i 1, Pi.single j 1]) :=
    ((ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp
      (hψ.continuous_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) ≤ 3))).measurable
  have he := (hind.comp h₁ h₂).integral_fun_mul_eq_mul_integral
    (h₁.comp hG).aestronglyMeasurable (h₂.comp hX).aestronglyMeasurable
  dsimp only [Function.comp_def] at he
  rw [he, hc, integral_const_mul, mul_assoc]

end KPZ.Foundations.ItoMean
