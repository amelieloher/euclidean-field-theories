module

public import SigmaModel.Statements.FieldLimit.Mesh
public import SigmaModel.Proofs.Field.Reverse.Generator
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! # Carré du champ for the mesh test (L8205–L8208).

The rotation generators and the Parseval frame used in the definition of
`fieldGradient` give the same bilinear energy. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R]

/-- Identification of the two tangent frames for a pair of scalar tests. -/
theorem rotationEnergy_pair (F H : (Site R R → Amb n) → ℝ)
    (q : Config (Site R R) n) :
    (∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) F (ambient q) *
      rotDeriv x (planeGenerator a) H (ambient q)) =
    ∑ x, ∑ a : Fin n, fieldGradient F q (fun _ => (x, a)) *
      fieldGradient H q (fun _ => (x, a)) := by
  classical
  refine Finset.sum_congr rfl fun x _ => ?_
  let D := (Complex.ofRealCLM.comp (fderiv ℝ F (ambient q))).comp
    (ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x)
  let D' := (Complex.ofRealCLM.comp (fderiv ℝ H (ambient q))).comp
    (ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x)
  have he := congrArg Complex.re (TorusProcessExists.frame_inner (q x) D D')
  have hframe (a : Fin n) : FormCalc.frame q (x, a) =
      Pi.single x (spinProj (q x) (EuclideanSpace.single a 1)) := by
    ext y j
    by_cases hy : y = x <;>
      simp [FormCalc.frame, FormCalc.ambFrame, tang, basisVec, spinProj, ambient, hy]
  simpa [D, D', rotDeriv, siteGenerator, ambient, fieldGradient,
    FormCalc.oneArr, hframe] using he

end

end SigmaModel.FieldMeshCovarianceProof
