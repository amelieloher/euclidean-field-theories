module

public import YMFlow.M3.Statements.Frames
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M3.Proofs.Reproduction.Assemble
import YMFlow.Lib.SUChart.RJ1

/-!
# x.reproduction (B:33-53, (e.reproduction))

The parts (i) and (iii) are proved in the helpers (`part_i`, `part_iii`); the invariance of the Laplace integral
under constant conjugation, from the library, gives part (ii). Only l.criticalfield, x.laplaceradius and
l.flowseries are used.
-/

public section

namespace YMFlow.M3.Proofs.Reproduction

/-- **x.reproduction.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.FixedField.Stmt N ε K) → (_root_.YMFlow.M2.CriticalField.Stmt N ε K) →
    (_root_.YMFlow.M2.Laplace.Stmt N ε K) → (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) →
    (_root_.YMFlow.M2.LaplaceAsymp.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    _root_.YMFlow.M3.Reproduction.Stmt N ε K :=
  fun _ _ K _ hCF _ hLR _ _ hFS _ => stmt_of_conj K hCF hLR hFS
    fun W Lc g _ hc hcδ β B => _root_.YMFlow.Lib.SUChart.laplaceInt_conj K W Lc g hc hcδ β B

end YMFlow.M3.Proofs.Reproduction
