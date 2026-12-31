module

public import SigmaModel.Statements.Tilt.MomentsAssembly

/-!
# TiltMoments from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Tilt.MomentsAsm

open MeasureTheory SigmaModel.Tilt SigmaModel.Compact SigmaModel.Stiff InformationTheory
open scoped ENNReal

/-- `TiltMoments` from its parts. -/
theorem _root_.SigmaModel.TiltMoments.proof_of (h : TiltDegreeDescent.Stmt) :
    TiltMoments.Stmt :=
  _root_.SigmaModel.tiltMoments_of_descent h

end SigmaModel.Tilt.MomentsAsm
