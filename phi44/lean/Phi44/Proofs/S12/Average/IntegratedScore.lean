module

public import Phi44.Proofs.S12.Average.Variance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Integrating the posterior score estimate

The earlier marginal bounds the integrated conditional variance in
Step 3 (paper lines 4254–4256). Only an upper bound is needed here.
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.Average

/-- An upper bound for posterior gradients, integrated under the
observation law. The bound involves only the earlier second moment. -/
public theorem integrated_posterior_score {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype U] (ν : Measure Y) (P : Kernel Y X) [IsMarkovKernel P]
    (F : X → ℂ) (hF : MemLp F 2 (P ∘ₘ ν)) (hFs : ∀ s, MemLp F 2 (P s))
    (G : Y → U → ℂ) (hG : ∀ u, MemLp (fun s => G s u) 2 ν)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, ∑ u, ‖G s u‖ ^ 2 ≤ C * varianceC (P s) F) :
    (∑ u, ∫ s, ‖G s u‖ ^ 2 ∂ν) ≤ C * ∫ z, ‖F z‖ ^ 2 ∂(P ∘ₘ ν) := by
  let f (z : X) := ‖F z‖ ^ 2
  have hf : Integrable f (P ∘ₘ ν) := OneForm.integrableNormSq hF
  have hi : Integrable (fun s => ∫ z, f z ∂P s) ν := by
    simpa only [f, Real.norm_of_nonneg (sq_nonneg _)] using Measure.integrable_integral_norm_of_integrable_comp hf
  have hp (s : Y) : ∑ u, ‖G s u‖ ^ 2 ≤ C * ∫ z, f z ∂P s := by
    have hh := h s
    rw [varianceC_eq _ (hFs s)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hC)
  rw [← integral_finsetSum _ (fun u _ => OneForm.integrableNormSq (hG u))]
  calc
    _ ≤ ∫ s, C * (∫ z, f z ∂P s) ∂ν :=
      integral_mono (integrable_finsetSum _ fun u _ => OneForm.integrableNormSq (hG u)) (hi.const_mul C) hp
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      rw [Measure.comp_eq_comp_const_apply] at hf ⊢
      exact (Kernel.integral_comp hf).symm

end Phi44.Proofs.Average
