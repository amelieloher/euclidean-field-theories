module

public import SigmaModel.Statements.Step.RestoredDiskAssembly
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Locally majorized holomorphic series, used at L7030–L7037. -/

public section

namespace SigmaModel

/-- Summable majorants in a neighborhood of every point suffice for holomorphic summation. -/
theorem DiskMajorized.differentiableOn_tsum {ι : Type} {U : Set ℂ} {f : ι → ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hm : ∀ a ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DiskMajorized (Metric.ball a ε) f) :
    DifferentiableOn ℂ (fun z => ∑' i, f i z) U := by
  intro a ha
  obtain ⟨ε, hε, hsub, N, hN, hbound⟩ := hm a ha
  have hd := Complex.differentiableOn_tsum_of_summable_norm hN
    (fun i => (hf i).mono hsub) Metric.isOpen_ball hbound
  exact (hd.differentiableAt (Metric.ball_mem_nhds a hε)).differentiableWithinAt

end SigmaModel
