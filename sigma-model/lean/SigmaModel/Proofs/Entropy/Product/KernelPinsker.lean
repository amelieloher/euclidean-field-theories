module

public import SigmaModel.Proofs.Entropy.Product.ConditionalKL
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationDensity
public import SigmaModel.Proofs.Entropy.KL.Pinsker

/-!
# Integrated conditional Pinsker

EntropyKernelPinsker, P2:L5351 and P2:L5763. Fibre total variation is measured
by the half-L¹ identity with dominating kernel κ + η.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel
namespace EntropyKernelPinsker

/-- Total variation for probability laws is half the L¹ distance of their densities
against their sum. -/
private theorem fibre_tv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Bg.tv μ ν = Bg.densityL1 (μ + ν) (μ.rnDeriv (μ + ν)) (ν.rnDeriv (μ + ν)) / 2 := by
  have hμ : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (by
    intro s
    simp only [Measure.add_apply]
    exact le_self_add)
  have hν : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (by
    intro s
    simp only [Measure.add_apply]
    exact le_add_self)
  have hμ' := Measure.lintegral_rnDeriv hμ
  have hν' := Measure.lintegral_rnDeriv hν
  rw [measure_univ] at hμ' hν'
  have h := (Bg.TotalVariationDensity.proof X (μ + ν) _ _
    (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _) 1 hμ'
    one_ne_zero ENNReal.one_ne_top hν').1 rfl
  simpa only [Measure.withDensity_rnDeriv_eq _ _ hμ, Measure.withDensity_rnDeriv_eq _ _ hν] using h

/-- Total variation is measurable for pairs of probability kernels on a
countably generated target. -/
theorem measurable_fibre_tv {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (κ η : Kernel W X) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun w => Bg.tv (κ w) (η w)) := by
  let ξ := κ + η
  have hξ (w : W) : ξ w = κ w + η w := add_apply _ _ _
  let f := fun p : W × X => κ.rnDeriv ξ p.1 p.2
  let g := fun p : W × X => η.rnDeriv ξ p.1 p.2
  have hf : Measurable f := Kernel.measurable_rnDeriv κ ξ
  have hg : Measurable g := Kernel.measurable_rnDeriv η ξ
  have hm := Measurable.lintegral_kernel_prod_right (κ := ξ)
    (f := fun w x => (f (w, x) - g (w, x)) + (g (w, x) - f (w, x)))
    ((hf.sub hg).add (hg.sub hf))
  convert hm.div_const 2 using 1
  funext w
  rw [fibre_tv, Bg.densityL1]
  congr 1
  rw [← hξ w]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := ξ) (a := w),
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := ξ) (a := w)] with x hx hy
  simp only [f, g, hx, hy]

end EntropyKernelPinsker

theorem EntropyKernelPinsker.proof : EntropyKernelPinsker.Stmt := by
  intro W X _ _ _ μ _ κ η _ _
  have hm := EntropyKernelPinsker.measurable_fibre_tv κ η
  refine ⟨hm, ?_⟩
  rw [(EntropyConditionalKL.proof W X μ κ η).2, ← lintegral_const_mul _ (hm.pow_const 2)]
  exact lintegral_mono fun w => EntropyPinsker.proof X (κ w) (η w)

end SigmaModel
