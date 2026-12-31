module

public import SigmaModel.Proofs.Lift.InverseSource.EvalCommon
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-! L4036–L4040. Linearity of the scalar Gaussian angle operator on
the source and its polynomial approximants. The additivity argument is
from SigmaModel/Proofs/Lift/UncutEquivariance/InverseLinear.lean. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg Bg.Homotopy LiftFlatScore MeasureTheory

variable {I Y : Type*} [Fintype I] [Fintype Y]

/-- Each fixed parameter slice of a cubic polynomial has polynomial jets. -/
theorem cubic_slice_jets (f : MvPolynomial (I ⊕ Y) ℝ) (hdeg : f.totalDegree ≤ 3)
    (w : Y → ℝ) : HasPolynomialJets (fun z => f.eval (Sum.elim z w)) := by
  have hsm : ContDiff ℝ (⊤ : ENat) (fun z : I → ℝ => (w,z)) :=
    contDiff_const.prodMk contDiff_id
  have hs' := (jointPolynomial_smooth f).comp hsm
  refine ⟨hs', ?_⟩
  intro r
  let s := max 1 ‖w‖
  let B := liftPolyNorm (fun _ => 1) f
  have hB := LiftFlat.polyNorm_nonneg (fun _ : I ⊕ Y => 1) (fun _ => zero_le_one) f
  have hs : 1 ≤ s := le_max_left _ _
  have hw : ‖w‖ ≤ s ^ 45 := (le_max_right _ _).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hs (by decide : 1 ≤ 45))
  let K := (3 : ℝ) ^ r * 2 ^ (3 * r) * B * s ^ 135
  refine ⟨K, 3, by dsimp [K, B]; positivity, fun z => ?_⟩
  have hj := jointPolynomial_jet f hdeg r (fun _ => 1) (fun _ => le_rfl) le_rfl hs
    (w,z) hw
  let L := ContinuousLinearMap.inr ℝ (Y → ℝ) (I → ℝ)
  have h := JetAt.affine L (w,0) (by simpa [L] using hj :
    JetAt r (fun q : (Y → ℝ) × (I → ℝ) => f.eval (Sum.elim q.2 q.1))
      ((w,0) + L z) (K * (1 + ‖z‖) ^ 3))
  rw [max_eq_left (ContinuousLinearMap.norm_inr_le_one ..), one_pow, mul_one] at h
  simpa [L] using h.norm_le r le_rfl

variable [DecidableEq I]

/-- Additivity of the angle integral on functions with polynomial jets. -/
theorem angle_add (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {f g : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (hg : HasPolynomialJets g) :
    gaussianG0 P m (f + g) = gaussianG0 P m f + gaussianG0 P m g := by
  funext z i
  have hf' := GaussianAngleDerivative.proof P m z f hP hf i
  have hg' := GaussianAngleDerivative.proof P m z g hP hg i
  simp only [gaussianG0, Pi.add_apply, mul_add]
  simp_rw [integral_add (hf'.2 _).1 (hg'.2 _).1]
  exact integral_add hf'.1 hg'.1

theorem angle_smul (P : Matrix I I ℝ) (m : I → ℝ) (a : ℝ) (f : (I → ℝ) → ℝ) :
    gaussianG0 P m (a • f) = a • gaussianG0 P m f := by
  funext z i
  simp only [gaussianG0, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (b := a), integral_const_mul]

/-- Separate a source into a quadratic and a cubic polynomial and their
remainder before applying the Gaussian angle operator. -/
theorem angle_decompose (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {f f₀ f₁ : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (hf₀ : HasPolynomialJets f₀) (hf₁ : HasPolynomialJets f₁) (g : ℝ) (z : I → ℝ) (i : I) :
    gaussianG0 P m f z i =
      gaussianG0 P m ((f - f₀) - g • f₁) z i +
        gaussianG0 P m f₀ z i + g * gaussianG0 P m f₁ z i := by
  have h₁ : HasPolynomialJets (g • f₁) := jets_mul (jets_const _) hf₁
  have hrem := jets_sub (jets_sub hf hf₀) h₁
  have he : f = ((f - f₀) - g • f₁) + f₀ + g • f₁ := by
    abel
  have h := angle_add P m hP (jets_add hrem hf₀) h₁
  rw [angle_add P m hP hrem hf₀, angle_smul, ← he] at h
  exact congr_fun (congr_fun h z) i

end SigmaModel.LiftInverseSource
