module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionDifference
import SigmaModel.Proofs.Drift.MapRegularity.ActionPolynomial
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-!
# Integrability of the action along the prediction

L2296–L2302. The finite quartic and sextic actions remain polynomials
after substituting the prediction and Gaussian field.
-/

public section

open MeasureTheory MvPolynomial
open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

/-- The two translated action terms have finite Gaussian moments. -/
theorem block_action_integrable {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (T : DriftTensors d X) (hF : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T.G I w = A w)
    (C : Matrix X X ℝ) (v : Y → Amb d) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
    let μ := Bg.gaussianCoords 0 (correctionCovariance (d := d) C)
    let f z := driftActionTerms Q T (correctionField (C * Qᵀ) v z) v
    Integrable (fun z => (f z).1) μ ∧ Integrable (fun z => (f z).2) μ := by
  classical
  let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
  let P := C * Qᵀ
  let mean (x : X) := ∑ y, P x y • v y
  let σ : ((X ⊕ Y) × Fin d) → MvPolynomial (X × Fin d) ℝ
    | (.inl x, j) => MvPolynomial.C (mean x j) + MvPolynomial.X (x, j)
    | (.inr y, j) => MvPolynomial.C (v y j)
  let ι := (X ⊕ Y) × Fin d
  let e := eval₂Hom MvPolynomial.C σ
  have hEval (z : X × Fin d → ℝ) :
      (eval z).comp e = eval (fun k : ι => Sum.elim (correctionField P v z) v k.1 k.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e]
    · rintro ⟨x | y, j⟩
      · simp only [e, RingHom.comp_apply, eval₂Hom_X', σ, eval_add, eval_C, eval_X, Sum.elim_inl]
        rfl
      · simp [e, σ]
  obtain ⟨p, q, hpq⟩ := DriftMapRegularity.action_polynomial weight hw site T hF hG
  constructor
  · refine (Bg.WickStep.integrableEval (correctionCovariance C) (e p)).congr ?_
    exact Filter.Eventually.of_forall fun z =>
      (DFunLike.congr_fun (hEval z) p).trans (congrArg Prod.fst (hpq (correctionField P v z) v))
  · refine (Bg.WickStep.integrableEval (correctionCovariance C) (e q)).congr ?_
    exact Filter.Eventually.of_forall fun z =>
      (DFunLike.congr_fun (hEval z) q).trans (congrArg Prod.snd (hpq (correctionField P v z) v))

end SigmaModel.DriftMapOneStepBounds
