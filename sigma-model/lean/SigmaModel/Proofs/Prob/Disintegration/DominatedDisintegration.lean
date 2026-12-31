module

public import SigmaModel.Statements.Prob.Disintegration
public import SigmaModel.Proofs.Prob.Disintegration.JointDisintegration

/-! Proof of `ProbDominatedDisintegration`, P2:L3927–3932. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel

namespace ProbDisintegration

private theorem fst_le_of_map_le {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel A Y) [IsMarkovKernel K]
    (γ : Measure (A × X)) {f : X → Y} (hf : Measurable f)
    (h : γ.map (Prod.map id f) ≤ μ ⊗ₘ K) : γ.fst ≤ μ := by
  have hh := Measure.map_mono h measurable_fst
  rw [Measure.map_map measurable_fst (measurable_id.prodMap hf)] at hh
  change γ.fst ≤ (μ ⊗ₘ K).fst at hh
  rwa [Measure.fst_compProd] at hh

private theorem fibre_map_le {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (μ : Measure A) [IsFiniteMeasure μ] (C : Kernel A X) [IsFiniteKernel C]
    (K : Kernel A Y) [IsFiniteKernel K] {f : X → Y} (hf : Measurable f)
    (h : (μ ⊗ₘ C).map (Prod.map id f) ≤ μ ⊗ₘ K) :
    ∀ᵐ a ∂μ, (C a).map f ≤ K a := by
  rw [← Measure.compProd_map hf] at h
  filter_upwards [ae_kernel_le_of_compProd_le μ (C.map f) K h] with a ha
  rwa [Kernel.map_apply C hf a] at ha

end ProbDisintegration

theorem ProbDominatedDisintegration.proof : ProbDominatedDisintegration.Stmt := by
  intro A X _ _ _ _ μ _ K _ γ h₁ h₂
  have hm := ProbDisintegration.fst_le_of_map_le μ K γ measurable_fst h₁
  obtain ⟨C, hC, heq⟩ := ProbDisintegration.joint_disintegration μ γ hm
  refine ⟨C, hC, heq, ?_⟩
  rw [heq] at h₁ h₂
  filter_upwards [ProbDisintegration.fibre_map_le μ C K measurable_fst h₁,
    ProbDisintegration.fibre_map_le μ C K measurable_snd h₂] with a ha hb
  exact ⟨ha, hb⟩

end SigmaModel
