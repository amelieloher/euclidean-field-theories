module

public import SigmaModel.Statements.Prob.Limits
public import SigmaModel.Proofs.Entropy.Moments.WeakIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-! # ProbWeakPairing, P2:L3188

Portmanteau passes the second-moment bound to the limiting law. The clipping
estimate in EntropyMoments then gives convergence of the original pairings.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

theorem ProbWeakPairing.proof : ProbWeakPairing.Stmt := by
  intro X _ _ _ μ ν hμ f C hf hC hM
  simp only [sq_abs] at hM
  have hsq : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hlim : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν : Measure X)) ≤ C := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hsq (fun x => sq_nonneg (f x))
      (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)).trans ?_
    exact liminf_le_of_frequently_le' (Eventually.of_forall hM).frequently
  have hbound (ρ : ProbabilityMeasure X)
      (h : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ρ : Measure X)) ≤ C) :
      Integrable (fun x => f x ^ 2) (ρ : Measure X) ∧
        (∫ x, f x ^ 2 ∂(ρ : Measure X)) ≤ C.toReal := by
    have hi := integrable_toReal_of_lintegral_ne_top hsq.measurable.ennreal_ofReal.aemeasurable
      (ne_top_of_le_ne_top hC.ne h)
    refine ⟨?_, ?_⟩
    · simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hi
    · rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => sq_nonneg (f x)) hsq.aestronglyMeasurable]
      exact ENNReal.toReal_mono hC.ne h
  have hfi (ρ : ProbabilityMeasure X) (h : Integrable (fun x => f x ^ 2) (ρ : Measure X)) :
      Integrable f (ρ : Measure X) :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h).integrable (by norm_num)
  exact ⟨fun m => hfi (μ m) (hbound (μ m) (hM m)).1,
    hfi ν (hbound ν hlim).1,
    EntropyMoments.tendsto_integral_of_uniform_sq hμ hf
      (fun m => hbound (μ m) (hM m)) (hbound ν hlim)⟩

end SigmaModel
