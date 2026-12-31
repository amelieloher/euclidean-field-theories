module

public import SigmaModel.Statements.FormCalc.Assembly
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.HilbertBottom.Closed
public import SigmaModel.Proofs.Bg.Forms.HilbertBottom.Bottom
public import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.Middle
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus

/-!
# Hodge calculus for finite spin configurations

`FormsHodge` assembles the closed exterior and Hodge graphs and their calculi
(paper L228–L241, L4725–L4749, L7400–L7425).
-/

public section

namespace SigmaModel.Bg

theorem FormsHodge.proof : FormsHodge.Stmt :=
  formsHodge_of ExtGraphClosed.proof ExtGraphComplex.proof HilbertComplexClosed.proof
    HilbertComplexBottom.proof HilbertComplexMiddle.proof SpectrumCalculus.proof

end SigmaModel.Bg
