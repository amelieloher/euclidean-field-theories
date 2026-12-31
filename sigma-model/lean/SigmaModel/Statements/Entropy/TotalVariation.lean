module

public import SigmaModel.Statements.Entropy.Relative

/-!
# Two facts on total variation (nodes b.tilt.couplings, u.tilt.cumulantdiam)

Mixtures of laws and Markov kernels (P2:L4795, L5759–5767), and expectations of square integrable
functions under two close laws (P2:L5251).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Total variation of mixtures: at most the mean of the fibre distances, and a Markov kernel does
not increase it (P2:L4795, L5759–5767). -/
def EntropyMixtureTV.Stmt : Prop :=
  ∀ (W X : Type*) [MeasurableSpace W] [MeasurableSpace X]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel W X) [IsMarkovKernel κ] [IsMarkovKernel η],
    Bg.tv (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫⁻ w, Bg.tv (κ w) (η w) ∂μ ∧
      Bg.tv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ Bg.tv μ ν

/-- Expectations under two laws differ by the root of their distance times the second moments:
maximal coupling and Cauchy–Schwarz (P2:L5251). -/
def EntropyMomentTV.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → ℂ),
    MemLp f 2 μ → MemLp f 2 ν → Measurable f →
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤
      (Bg.tv μ ν).toReal ^ (1 / 2 : ℝ) *
        ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) + (∫ x, ‖f x‖ ^ 2 ∂ν) ^ (1 / 2 : ℝ))

end SigmaModel
