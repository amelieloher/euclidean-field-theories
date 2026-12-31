module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Kernel domination from joint domination, for P2:L3927. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ProbDisintegration

private theorem withDensity_le_of_le_one {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X] (K : Kernel A X) [IsSFiniteKernel K]
    {f : A → X → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hle : ∀ a x, f a x ≤ 1) (a : A) :
    K.withDensity f a ≤ K a := by
  rw [Kernel.withDensity_apply K hf]
  calc
    (K a).withDensity (f a) ≤ (K a).withDensity 1 :=
      withDensity_mono (ae_of_all (K a) (hle a))
    _ = K a := withDensity_one

/-- A dominated joint measure is represented by a pointwise dominated kernel. -/
theorem exists_dominated_kernel {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel A X) [IsFiniteKernel K]
    (γ : Measure (A × X)) (h : γ ≤ μ ⊗ₘ K) :
    ∃ C : Kernel A X, IsFiniteKernel C ∧ (∀ a, C a ≤ K a) ∧ γ = μ ⊗ₘ C := by
  let : IsFiniteMeasure γ := isFiniteMeasure_of_le (μ ⊗ₘ K) h
  let f : A → X → ℝ≥0∞ := fun a x => min ((γ.rnDeriv (μ ⊗ₘ K)) (a, x)) 1
  have hf : Measurable (Function.uncurry f) :=
    (Measure.measurable_rnDeriv γ (μ ⊗ₘ K)).min measurable_const
  have hb (a : A) (x : X) : f a x ≤ 1 := min_le_right _ _
  have hC : IsFiniteKernel (K.withDensity f) :=
    Kernel.isFiniteKernel_withDensity_of_bounded K ENNReal.one_ne_top hb
  refine ⟨K.withDensity f, hC, withDensity_le_of_le_one K hf hb, ?_⟩
  rw [Measure.compProd_withDensity hf]
  have heq : (fun p : A × X => f p.1 p.2) =ᵐ[μ ⊗ₘ K] γ.rnDeriv (μ ⊗ₘ K) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with p hp using min_eq_left hp
  rw [withDensity_congr_ae heq, Measure.withDensity_rnDeriv_eq _ _ h.absolutelyContinuous]

/-- Domination of joint laws with a common base descends to the fibres almost everywhere. -/
theorem ae_kernel_le_of_compProd_le {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    (μ : Measure A) [IsFiniteMeasure μ] (K L : Kernel A X)
    [IsFiniteKernel K] [IsFiniteKernel L] (h : μ ⊗ₘ K ≤ μ ⊗ₘ L) :
    ∀ᵐ a ∂μ, K a ≤ L a := by
  obtain ⟨C, hC, hle, heq⟩ := exists_dominated_kernel μ L (μ ⊗ₘ K) h
  filter_upwards [Kernel.ae_eq_of_compProd_eq heq] with a ha
  rw [ha]
  exact hle a

end SigmaModel.ProbDisintegration
