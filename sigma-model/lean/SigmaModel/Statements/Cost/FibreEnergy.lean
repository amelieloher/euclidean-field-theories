module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.FormCalc.Products

/-! u.s1213.measurable (L4752–L4753, L4836–L4840, L4940), extending the corrected statement to the joint
energy of the two-label tests over the microscopic exterior law. -/

@[expose] public section

namespace SigmaModel

open MeasureTheory FormCalc

/-- The closed joint energy, infinite off its domain, is measurable in the exterior.
Use the common smooth core in `Bg.FibreMeasurable.Stmt` and `Bg.FormCore.Stmt`.
Use the increasing limit of the penalised joint graph energies for approximation of
V in L², taking each infimum over a common countable family of smooth forms.
The conditional kernel detects the fibres where `boxCls` takes its zero default. -/
def CostFibreEnergyMeasurable.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n p t w : ℕ), 2 ≤ n →
    ∀ (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ), (∀ x, sp x ≠ 0) →
    ∀ (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜),
      Measurable V →
      Measurable fun η => hodgeEnergy sp (boxCls β Q V η)

end SigmaModel
