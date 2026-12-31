module

public import SigmaModel.Statements.Gap.Assembly
public import SigmaModel.Statements.Main2
public import SigmaModel.Statements.Main
public import SigmaModel.Proofs.Gap.Setup
public import SigmaModel.Proofs.Gap.Readout
public import SigmaModel.Proofs.Gap.Resample
public import SigmaModel.Proofs.Gap.Finiteness
public import SigmaModel.Proofs.Gap.TorusHigher
public import SigmaModel.Proofs.Gap.TorusThree

/-!
# t.gap from the statements of the parts
P2:L285–292, L5770–6339.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

/-- The deduction of t.gap (P2:L285–292, L5770–6339) from the clock theorem of Section 6 and the
statements of the parts, each premise being a statement of one part. The first conclusion is the
main statement, the second the input of Section 12. -/
theorem gap_from_clock
    -- the chain: Stiff with Moves and Ends, Pred, Hist, Del, Grad, Cal
    (clock : CompactStiffness.Stmt) (pred : GapChainPrediction.Stmt)
    (rev : GapChainReverse.Stmt) (resid : GapChainResidual.Stmt) (scale : GapChainScale.Stmt)
    (init : GapChainInitial.Stmt) (proj : GapChainProjection.Stmt)
    (samp : CalSamplingPieces.Stmt) (refLaw : CalReferenceLaw.Stmt)
    (incr : CalSamplingIncrements.Stmt) (read : GradLocalFunReading.Stmt)
    -- resampling: Gap
    (parallel : GapParallel.Stmt) (average : GapAverage.Stmt) (resample : GapResample.Stmt)
    (last3 : GapLastThree.Stmt) (last4 : GapLastHigher.Stmt)
    -- costs: Del
    (omitted : DelOmissionL2.Stmt) (diskL2 : DelDiskL2.Stmt)
    (remove : DelRegularRemoval.Stmt) (insert : DelInsertion.Stmt) (disk : DelDiskChange.Stmt)
    (frames : DelFrameExists.Stmt)
    -- scalar statements: Gap
    (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (normalize4 : GapNormalizeHigher.Stmt) (iterate : GapHigherRecurrence.Stmt)
    (product : GapInsertionProduct.Stmt) (weighted : GapThreeWeightedSum.Stmt)
    (normalize3 : GapNormalizeThree.Stmt) (absorb : GapCostAbsorb.Stmt)
    -- plane and closure: Range; upper bound: Paper 1
    (plane : RelaxGapPlane.Stmt) (close : RelaxGapClosure.Stmt) (upper : TheoremE.Stmt) :
    TheoremGap.Stmt ∧ RelaxGapLower.Stmt := by
  have readout := GapChainReadout.proof_of (GapChainSetup.proof_of clock) pred rev resid scale
    init proj samp refLaw
  have res := GapActualResample.proof_of parallel average incr resample
  have finite := GapDiskFiniteness.proof_of omitted diskL2
  have lower := assembleGapLower
    (GapTorusHigher.proof_of readout res last4 incr remove sums terminal normalize4 iterate read)
    (GapTorusThree.proof_of readout res last3 incr remove insert disk frames finite sums terminal
      product weighted normalize3 absorb read) plane close
  exact ⟨assembleGap lower upper,gapLowerToRange lower⟩

end SigmaModel
