module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Lattice.PlaneHeat

/-!
# e.field.past and u.model.kernel-l2 (L487–L504, L8146–L8153, L8266)

The heat profile estimates apply before any choice of probability space.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- e.field.past (L8148–L8153). Use `Bg.PlaneHeat.Stmt` and `Bg.PlaneHeatPast.Stmt`
with the fixed `planeHeat`. Bounded support gives the first moment and L¹ membership
from L². The anchor is smooth with bounded support. The mass-zero identity is used
at L8192, the L² tail at L8236, and the kernel increment estimate at L8266.
With `IsLimitData.measurable_noise`, square integrability licenses the noise integral.
The first clause contains u.model.kernel-l2 (L499–L504): smooth tests of compact support
are square integrable with bounded support. -/
def FieldPast.Stmt : Prop :=
  ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T ρ : ℝ, 0 ≤ T → 0 < ρ →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E2 → ℝ), MemLp f 2 volume →
      (∀ x, ρ < ‖x‖ → f x = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2)) ∧
        (∀ v : ℝ, 1 ≤ v →
          let g := fun x => limitKernel h t f (-v, x)
          Integrable g ∧ MemLp g 2 volume ∧ (∫ x, g x) = 0 ∧
          ENNReal.ofReal (Real.sqrt v) * eLpNorm g 1 volume +
              ENNReal.ofReal v * eLpNorm g 2 volume ≤
            ENNReal.ofReal C * eLpNorm f 1 volume) ∧
        ∀ d : ℝ, 0 ≤ d → t + d ≤ T →
          eLpNorm (limitKernel h (t + d) f - limitKernel h t f) 2 volume ≤
            ENNReal.ofReal (Real.sqrt (2 * d)) * eLpNorm f 2 volume

end SigmaModel
