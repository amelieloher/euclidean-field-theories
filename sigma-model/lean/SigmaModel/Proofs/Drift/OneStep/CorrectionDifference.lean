module

public import SigmaModel.Defs.Drift.Tensors
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differences at fixed Gaussian covariance for `DriftMapOneStepBounds`

L2385 and L2396. In the first correction, only the quartic action changes
at fixed covariance. In the second correction, fixing that quartic action
leaves only the change in the sextic expectation.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

variable {d : ℕ} {X Y : Type} [Fintype Y]

/-- The shifted field used in the finite Gaussian corrections. -/
@[expose] noncomputable def correctionField (P : Matrix X Y ℝ) (v : Y → Amb d)
    (z : X × Fin d → ℝ) (x : X) : Amb d :=
  (∑ y, P x y • v y) + WithLp.toLp 2 (fun i => z (x, i))

/-- The site covariance repeated independently in the tangent coordinates. -/
def correctionCovariance (C : Matrix X X ℝ) :
    Matrix (X × Fin d) (X × Fin d) ℝ :=
  fun x y => if x.2 = y.2 then C x.1 y.1 else 0

variable [Fintype X] [DecidableEq X]

/-- At a common covariance, the difference of first corrections is the
Gaussian expectation of the quartic difference. -/
theorem gaussian_first_sub (Q : Matrix Y X ℝ) (T T' : DriftTensors d X)
    (C : Matrix X X ℝ) (v : Y → Amb d)
    (h : Integrable (fun z => (driftActionTerms Q T (correctionField (C * Qᵀ) v z) v).1)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (h' : Integrable (fun z => (driftActionTerms Q T' (correctionField (C * Qᵀ) v z) v).1)
      (Bg.gaussianCoords 0 (correctionCovariance C))) :
    (driftGaussianTerms Q T C v).1 - (driftGaussianTerms Q T' C v).1 =
      ∫ z, (T.F - T'.F).diag (correctionField (C * Qᵀ) v z) / 24
        ∂Bg.gaussianCoords 0 (correctionCovariance C) := by
  change (∫ z, (driftActionTerms Q T (correctionField (C * Qᵀ) v z) v).1
      ∂Bg.gaussianCoords 0 (correctionCovariance C)) -
    (∫ z, (driftActionTerms Q T' (correctionField (C * Qᵀ) v z) v).1
      ∂Bg.gaussianCoords 0 (correctionCovariance C)) = _
  rw [← integral_sub h h']
  congr 1
  funext z
  simp only [driftActionTerms, DriftTensor.diag, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

/-- At fixed covariance and fixed quartic the variance terms cancel, so the
second correction changes by the expectation of the sextic difference. -/
theorem gaussian_second_sub (Q : Matrix Y X ℝ) (T T' : DriftTensors d X)
    (C : Matrix X X ℝ) (v : Y → Amb d) (hF : T.F = T'.F)
    (h : Integrable (fun z => (driftActionTerms Q T (correctionField (C * Qᵀ) v z) v).2)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (h' : Integrable (fun z => (driftActionTerms Q T' (correctionField (C * Qᵀ) v z) v).2)
      (Bg.gaussianCoords 0 (correctionCovariance C))) :
    (driftGaussianTerms Q T C v).2 - (driftGaussianTerms Q T' C v).2 =
      ∫ z, (T.G - T'.G).diag (correctionField (C * Qᵀ) v z) / 720
        ∂Bg.gaussianCoords 0 (correctionCovariance C) := by
  let μ := Bg.gaussianCoords 0 (correctionCovariance (d := d) C)
  let R (U : DriftTensors d X) (z : X × Fin d → ℝ) :=
    driftActionTerms Q U (correctionField (C * Qᵀ) v z) v
  let variance (f : (X × Fin d → ℝ) → ℝ) :=
    ∫ z, (f z - ∫ u, f u ∂μ) ^ 2 ∂μ
  have hR : (fun z => (R T z).1) = fun z => (R T' z).1 := by
    funext z
    simp only [R, driftActionTerms, hF]
  change ((∫ z, (R T z).2 ∂μ) - variance (fun z => (R T z).1) / 2) -
    ((∫ z, (R T' z).2 ∂μ) - variance (fun z => (R T' z).1) / 2) = _
  rw [hR, sub_sub_sub_cancel_right, ← integral_sub h h']
  congr 1
  funext z
  simp only [driftActionTerms, DriftTensor.diag, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

end SigmaModel.DriftMapOneStepBounds
