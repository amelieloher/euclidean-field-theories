module

public import SigmaModel.Defs.Lift.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Vector

/-! Regularity of the finite vector inverse, for PinTensorResidual (L4458–L4461, L4489).
The inverse is alternating and ignores discarded Gaussian coordinates when the source
and perturbation do. -/

public section

open scoped Matrix
open MeasureTheory
namespace SigmaModel.PinTensorResidual

open Bg Bg.Homotopy
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (hP : P.PosDef)
    (hW : HasPolynomialJets W) (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (j : I) :
    HasPolynomialJets (fun x => liftInverseVectorStep P m W F x j) := by
  have hG := (GaussianHomotopyVector.proof P m F hP hf).2.1
  have hsum := jets_sum Finset.univ fun i _ => jets_mul (jets_coordDeriv hW i) (hG i j)
  have he : (fun x => liftInverseVectorStep P m W F x j) = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG1 P m F z i j) := by
    funext z
    simp [liftInverseVectorStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

/-- Every coefficient of the finite vector inverse has polynomial jets. -/
theorem inverse_jets (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (hP : P.PosDef)
    (hW : HasPolynomialJets W) (hf : ∀ i, HasPolynomialJets (fun x => F x i))
    (J : ℕ) (i j : I) :
    HasPolynomialJets (fun z => liftInverseVector P m W F J z i j) := by
  have hiter (k : ℕ) : ∀ i, HasPolynomialJets
      (fun z => ((liftInverseVectorStep P m W)^[k] F) z i) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact step_jets P m W _ hP hW ih
  have he : (fun z => liftInverseVector P m W F J z i j) =
      ∑ k ∈ Finset.range (J+1),
        (fun z => gaussianG1 P m ((liftInverseVectorStep P m W)^[k] F) z i j) := by
    funext z
    simp [liftInverseVector, Finset.sum_apply]
  rw [he]
  exact jets_sum _ fun k _ => (GaussianHomotopyVector.proof P m _ hP (hiter k)).2.1 i j

omit [DecidableEq I] in
/-- Derivatives of a smooth function constant in the directions killed by an
idempotent projection have the same invariance. -/
theorem fderiv_projected_arg (T : Matrix I I ℝ) (hi : T * T = T)
    {f : (I → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ z, f (T *ᵥ z) = f z) (z : I → ℝ) :
    fderiv ℝ f (T *ᵥ z) = fderiv ℝ f z := by
  let b := T *ᵥ z - z
  have he (y : I → ℝ) : f (y + b) = f y := by
    rw [← h (y + b), ← h y]
    simp [b, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi]
  have hz : z + b = T *ᵥ z := by dsimp [b]; abel
  have hd := ((hf (z+b)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b))
  have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (he y).symm)
  simpa [hz] using hd'.unique (hf z).hasFDerivAt

private theorem g1_project_arg (T P : Matrix I I ℝ) (hi : T * T = T)
    (m : I → ℝ) (F : (I → ℝ) → I → ℝ) (h : ∀ z, F (T *ᵥ z) = F z)
    (z : I → ℝ) (i j : I) :
    gaussianG1 P m F (T *ᵥ z) i j = gaussianG1 P m F z i j := by
  have ha (ζ : I → ℝ) (θ : ℝ) :
      T *ᵥ gaussianAngle m (T *ᵥ z) ζ θ = T *ᵥ gaussianAngle m z ζ θ := by
    have he (v : I → ℝ) : gaussianAngle m v ζ θ =
        m + Real.cos θ • (v - m) + Real.sin θ • ζ := by
      ext i
      simp [gaussianAngle]
    simp only [he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hi]
  have he (ζ : I → ℝ) (θ : ℝ) :
      F (gaussianAngle m (T *ᵥ z) ζ θ) = F (gaussianAngle m z ζ θ) := by
    rw [← h (gaussianAngle m (T *ᵥ z) ζ θ), ha, h]
  simp_rw [gaussianG1, he]

/-- Projection invariance in the argument of the finite vector inverse. -/
theorem inverse_projected_arg (T P : Matrix I I ℝ) (hi : T * T = T)
    (m : I → ℝ) (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ)
    (hW : Differentiable ℝ W) (hWp : ∀ z, W (T *ᵥ z) = W z)
    (hFp : ∀ z, F (T *ᵥ z) = F z) (J : ℕ) (z : I → ℝ) (i j : I) :
    liftInverseVector P m W F J (T *ᵥ z) i j = liftInverseVector P m W F J z i j := by
  have hiter (k : ℕ) : ∀ z, ((liftInverseVectorStep P m W)^[k] F) (T *ᵥ z) =
      ((liftInverseVectorStep P m W)^[k] F) z := by
    induction k with
    | zero => exact hFp
    | succ k ih =>
      intro z
      simp only [Function.iterate_succ_apply']
      funext j
      change -(∑ i, coordDeriv i W (T *ᵥ z) *
        gaussianG1 P m ((liftInverseVectorStep P m W)^[k] F) (T *ᵥ z) i j) =
        -(∑ i, coordDeriv i W z *
          gaussianG1 P m ((liftInverseVectorStep P m W)^[k] F) z i j)
      simp_rw [g1_project_arg T P hi m _ ih z, coordDeriv,
        fderiv_projected_arg T hi hW hWp z]
  unfold liftInverseVector
  exact Finset.sum_congr rfl fun k _ => g1_project_arg T P hi m _ (hiter k) z i j

private theorem g1_skew (P : Matrix I I ℝ) (m : I → ℝ)
    (F : (I → ℝ) → I → ℝ) (z : I → ℝ) (i j : I) :
    gaussianG1 P m F z i j = -gaussianG1 P m F z j i := by
  unfold gaussianG1
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ζ
  simp [wedgeCoeffs]

/-- The ordered-pair coefficients of the inverse are alternating. -/
theorem inverse_skew (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (J : ℕ)
    (z : I → ℝ) (i j : I) :
    liftInverseVector P m W F J z i j = -liftInverseVector P m W F J z j i := by
  unfold liftInverseVector
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => g1_skew P m _ z i j

end
end SigmaModel.PinTensorResidual
