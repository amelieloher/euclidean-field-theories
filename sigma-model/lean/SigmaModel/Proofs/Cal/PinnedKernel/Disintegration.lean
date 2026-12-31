module

public import SigmaModel.Proofs.Prob.Kernels.DensityDisintegration
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Weighted product disintegration for CalPinnedKernel
P2:L4672,L4898–4902. An exterior factor changes the first marginal of a
product density. A measurable reconstruction can then use the sampled exterior.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPinnedKernel

/-- Weighting the first coordinate of a joint density preserves its conditional kernel. -/
theorem disintegrate_weighted_product {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    {w : A → X → ℝ≥0∞} {c : A → ℝ≥0∞}
    (K : Kernel A X) [IsMarkovKernel K]
    (hw : Measurable (Function.uncurry w)) (hc : Measurable c)
    (h0 : ∀ a, (ν.withDensity (w a)) Set.univ ≠ 0)
    (hfin : ∀ a, (ν.withDensity (w a)) Set.univ ≠ ∞)
    (hK : ∀ a, K a = normalize (ν.withDensity (w a))) :
    let J := (μ.prod ν).withDensity (fun p => c p.1 * w p.1 p.2)
    J = J.map Prod.fst ⊗ₘ K := by
  dsimp only
  have h := ProbDensityDisintegration.proof A X μ ν w K hw h0 hfin hK
  have hm : SFinite (μ.withDensity fun a => ∫⁻ x, w a x ∂ν) := inferInstance
  have hj :
      (μ.prod ν).withDensity (fun p => c p.1 * w p.1 p.2) =
        ((μ.withDensity fun a => ∫⁻ x, w a x ∂ν).withDensity c) ⊗ₘ K := by
    rw [Measure.withDensity_compProd hc, ← h]
    refine (congrArg ((μ.prod ν).withDensity) ?_).trans
      (withDensity_mul (μ.prod ν) hw (hc.comp measurable_fst))
    funext p
    exact mul_comm _ _
  rw [hj]
  change _ = (((μ.withDensity _).withDensity c) ⊗ₘ K).fst ⊗ₘ K
  rw [Measure.fst_compProd]

/-- Reconstructing the second coordinate of a composition product, using both coordinates. -/
theorem map_compProd_reconstruct {A X Q : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Q]
    (μ : Measure A) [SFinite μ] (K : Kernel A X) [IsSFiniteKernel K]
    (L : Kernel A Q) [IsSFiniteKernel L] {f : A × X → Q} (hf : Measurable f)
    (hL : ∀ a, L a = (K a).map (fun x => f (a,x))) :
    (μ ⊗ₘ K).map (fun p => (p.1, f p)) = μ ⊗ₘ L := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.compProd_apply (hs.preimage (measurable_fst.prodMk hf)),
    Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have hfa : Measurable (fun x => f (a,x)) := hf.comp measurable_prodMk_left
  rw [hL, Measure.map_apply hfa (measurable_prodMk_left hs)]
  rfl

end SigmaModel.CalPinnedKernel
