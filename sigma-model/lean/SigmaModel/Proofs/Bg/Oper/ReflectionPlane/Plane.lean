module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import SigmaModel.Proofs.Bg.Oper.ReflectionPlane.Continuous
import SigmaModel.Proofs.Bg.Oper.ReflectionPlane.Extension

/-!
# Plane reflection positivity

`ReflectionPlane` combines the continuous torus limit (L6582–L6585, L6599)
with extension to bounded measurable local tests for the form at L285–L289.
-/

public section

namespace SigmaModel.Bg

theorem ReflectionPlane.proof : ReflectionPlane.Stmt := by
  intro n β hn hβ R _ hR hE μ _ hμ k hk A hA
  exact ReflectionPlaneExtension.proof n μ k A
    (ReflectionPlaneContinuous.proof n β hn hβ R hR hE μ hμ k hk A hA)

end SigmaModel.Bg
