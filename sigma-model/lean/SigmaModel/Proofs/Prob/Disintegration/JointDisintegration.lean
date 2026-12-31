module

public import Mathlib.Probability.Kernel.CondDistrib
public import SigmaModel.Proofs.Prob.Disintegration.KernelDomination

/-! Disintegration against a dominating exterior marginal, for P2:L3927. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.ProbDisintegration

/-- Disintegration against a finite measure dominating the first marginal. -/
theorem joint_disintegration {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (μ : Measure A) [IsFiniteMeasure μ]
    (γ : Measure (A × X)) (h : γ.fst ≤ μ) :
    ∃ C : Kernel A X, IsFiniteKernel C ∧ γ = μ ⊗ₘ C := by
  have : IsFiniteMeasure γ := ⟨by
    have hh := h univ
    rw [Measure.fst_apply MeasurableSet.univ, preimage_univ] at hh
    exact lt_of_le_of_lt hh (measure_lt_top μ univ)⟩
  let D := condDistrib Prod.snd Prod.fst γ
  have hd : γ.fst ⊗ₘ D = γ := by
    rw [Measure.fst]
    dsimp only [D]
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable,
      Measure.map_id']
  have hdom : γ ≤ μ ⊗ₘ D := by
    rw [← hd, Measure.le_iff]
    intro B hB
    rw [Measure.compProd_apply hB, Measure.compProd_apply hB]
    exact lintegral_mono' h le_rfl
  obtain ⟨C, hC, _, heq⟩ := exists_dominated_kernel μ D γ hdom
  exact ⟨C, hC, heq⟩

end SigmaModel.ProbDisintegration
