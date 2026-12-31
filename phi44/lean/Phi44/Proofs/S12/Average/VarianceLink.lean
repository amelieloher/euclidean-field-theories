module

public import Phi44.Proofs.S12.Average.Variance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Integrating the conditional variance bound

A step of the reverse martingale decomposition with the right-hand side
of Brascamp–Lieb integrated using the earlier marginal (paper lines 4258–4261).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

/-- An integrated one-step bound for the decrease in variance. -/
public theorem variance_step_le {Ω Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype U] (ν : Measure Y) [IsProbabilityMeasure ν] (P : Kernel Y Ω) [IsMarkovKernel P]
    (F : Ω → ℂ) (hF : MemLp F 2 (P ∘ₘ ν)) (hFs : ∀ᵐ y ∂ν, MemLp F 2 (P y))
    (hmean : MemLp (fun y => ∫ x, F x ∂P y) 2 ν)
    (G : Ω → U → ℂ) (hG : ∀ u, MemLp (fun x => G x u) 2 (P ∘ₘ ν)) (C : ℝ)
    (hVar : ∀ᵐ y ∂ν, varianceC (P y) F ≤ C * ∑ u, ∫ x, ‖G x u‖ ^ 2 ∂P y) :
    varianceC (P ∘ₘ ν) F ≤ C * (∑ u, ∫ x, ‖G x u‖ ^ 2 ∂(P ∘ₘ ν)) +
      varianceC ν (fun y => ∫ x, F x ∂P y) := by
  let m y := ∫ x, F x ∂P y
  let v y := ∫ x, ‖F x‖ ^ 2 ∂P y
  have hFi : Integrable (fun x => ‖F x‖ ^ 2) (P ∘ₘ ν) := OneForm.integrableNormSq hF
  have hv : Integrable v ν := by
    simpa only [v, Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hFi
  have hm : Integrable (fun y => ‖m y‖ ^ 2) ν := OneForm.integrableNormSq hmean
  have hvar : Integrable (fun y => varianceC (P y) F) ν := by
    apply (hv.sub hm).congr
    filter_upwards [hFs] with y hy
    exact (varianceC_eq (P y) hy).symm
  have hi (u : U) : Integrable (fun x => ‖G x u‖ ^ 2) (P ∘ₘ ν) :=
    OneForm.integrableNormSq (hG u)
  have hj (u : U) : Integrable (fun y => ∫ x, ‖G x u‖ ^ 2 ∂P y) ν := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp (hi u)
  have hb : (∫ y, varianceC (P y) F ∂ν) ≤ C * ∑ u, ∫ x, ‖G x u‖ ^ 2 ∂(P ∘ₘ ν) := by
    calc
      _ ≤ ∫ y, C * ∑ u, ∫ x, ‖G x u‖ ^ 2 ∂P y ∂ν :=
        integral_mono_ae hvar ((integrable_finsetSum _ fun u _ => hj u).const_mul C) hVar
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun u _ => hj u)]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := hi u
        rw [Measure.comp_eq_comp_const_apply] at hu ⊢
        exact (Kernel.integral_comp hu).symm
  rw [varianceC_comp ν P hF hFs hmean]
  exact add_le_add_left hb _

end Phi44.Proofs.Average
