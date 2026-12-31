module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# b.maximal-coupling

User l.lift.resample couples the outputs blockwise at L3826 and L3836–L3844.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- The overlap construction for two jointly measurable probability densities. The
marginals of the kernel are the prescribed laws for every parameter, including equal
inputs. Joint measurability and unit mass for the observations come from the density
formula at L764–L772. The mismatch set is measurable by `MeasurableEq`. -/
def MaximalCoupling.Stmt : Prop :=
  ∀ (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
    (base : Measure X) [IsFiniteMeasure base] (f g : Ω × X → ℝ≥0∞),
    Measurable f → Measurable g →
    (∀ η, ∫⁻ x, f (η, x) ∂base = 1) → (∀ η, ∫⁻ x, g (η, x) ∂base = 1) →
    ∃ κ : Kernel Ω (X × X), IsMarkovKernel κ ∧ ∀ η,
      IsCoupling (base.withDensity fun x => f (η, x)) (base.withDensity fun x => g (η, x)) (κ η) ∧
        κ η {p | p.1 ≠ p.2} =
          (∫⁻ x, (f (η, x) - g (η, x)) + (g (η, x) - f (η, x)) ∂base) / 2

/-- One more step of a chain: a coupling followed by a kernel of couplings (L3826-L3843). -/
def CouplingChain.Stmt : Prop :=
  ∀ (X Y X' Y' : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) (K : Kernel X X') (K' : Kernel Y Y')
    (κ : Kernel (X × Y) (X' × Y')),
    IsCoupling μ ν π → (∀ p, IsCoupling (K p.1) (K' p.2) (κ p)) →
    IsCoupling (μ.bind K) (ν.bind K') (π.bind κ)

end SigmaModel.Bg
