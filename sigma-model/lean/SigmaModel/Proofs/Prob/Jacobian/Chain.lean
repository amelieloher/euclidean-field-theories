module

public import SigmaModel.Proofs.Prob.Jacobian.Extended
public import SigmaModel.Proofs.Prob.Jacobian.Tangent

/-!
# ProbSphereJacobianChain (P2:L1839–1845)
-/

public section

namespace SigmaModel

open Bg ProbJacobian

theorem ProbSphereJacobianChain.proof : ProbSphereJacobianChain.Stmt := by
  intro I _ n hn T S F G hd he q
  have hF := (hd (S q)).1.differentiableAt (by simp)
  have hG := (hd q).2.differentiableAt (by simp)
  have hFG : fderiv ℝ (F ∘ G) (ambientConfig q) =
      (fderiv ℝ F (ambientConfig (S q))).comp (fderiv ℝ G (ambientConfig q)) := by
    rw [← (he q).2]
    exact fderiv_comp _ ((he q).2.symm ▸ hF) hG
  simp only [sphereJacobian_eq, Function.comp_apply]
  rw [hFG, extendedMap_comp q (S q) (T (S q)), LinearMap.det_comp, abs_mul]
  exact fun v hv => derivative_tangent S G q hG (fun p => (he p).2) v hv

end SigmaModel

