module

public import SigmaModel.Defs.Spins
public import SigmaModel.Statements.Bg.Oper.TraceClass

/-!
# u.model.trace

The row-transfer dictionary of L275–L284. Used by the rectangular comparison,
cylinder mass, and counting at L6219–L6232, L6561–L6578 and L7115–L7119.
The gluing holds for all sides, also with the loops and double bonds at sides one and two. For the trace the
periods are at least three, and β > 0 gives positivity of the crossing kernel.
Reuse the kernel, eigenbasis and trace API of b.traceclass.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-- Joining bonds have full energy and within-row bonds have half their energy.
The rows are indexed by Fin w in cyclic order. -/
noncomputable def rowTransferKernel (β : ℝ) {n w : ℕ}
    (q : Config (Fin w) n × Config (Fin w) n) : ℂ :=
  Real.exp (-(β / 2 * ∑ i : Fin w, ‖(q.1 i : Amb n) - (q.2 i : Amb n)‖ ^ 2 +
    β / 4 * ∑ i : Fin w, (‖(q.1 i : Amb n) - (q.1 (Bg.cycleNext i) : Amb n)‖ ^ 2 +
      ‖(q.2 i : Amb n) - (q.2 (Bg.cycleNext i) : Amb n)‖ ^ 2)))

/-- Gluing the cyclic product restores exactly one full energy per bond (L275–L284), at all sides
from one on. -/
def RowPartitionCycle.Stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (β : ℝ), ∀ (t w : ℕ) [NeZero t] [NeZero w],
    let ν := productUnif (Fin w) n
    let g := fun q : Fin t → Config (Fin w) n =>
      ∏ i : Fin t, rowTransferKernel β (q i, q (Bg.cycleNext i))
    Integrable g (Measure.pi fun _ => ν) ∧
      (partitionFn β t w n : ℂ) = ∫ q, g q ∂Measure.pi (fun _ => ν)

/-- The row operator exists uniquely, is positive and compact, and its positive
integer powers have trace equal to the partition integral on legal periods (L275–L284).
Use b.traceclass and RowPartitionCycle. -/
def RowTrace.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β → ∀ (w : ℕ) [NeZero w], 3 ≤ w →
    let ν := productUnif (Fin w) n
    let k := rowTransferKernel (n := n) (w := w) β
    (∃! K : Bg.OperatorL2 ν →L[ℂ] Bg.OperatorL2 ν, Bg.RepresentsKernel ν ν k K) ∧
    ∀ K : Bg.OperatorL2 ν →L[ℂ] Bg.OperatorL2 ν, Bg.RepresentsKernel ν ν k K →
      K.IsPositive ∧ IsCompactOperator K ∧
      (∃ (ι : Type) (e : HilbertBasis ι ℂ (Bg.OperatorL2 ν)) (ev : ι → ℝ),
        Bg.TraceClass.IsEigenbasis K e ev) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℂ (Bg.OperatorL2 ν)) (ev : ι → ℝ),
        Bg.TraceClass.IsEigenbasis K e ev → Summable (fun i => ev i ^ 2) ∧
        ∀ (t : ℕ) [NeZero t], 3 ≤ t →
          Summable (fun i => inner ℂ (e i) ((K ^ t) (e i))) ∧
          Bg.traceInBasis e (K ^ t) = (partitionFn β t w n : ℂ)

end SigmaModel
