module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Vector
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian

/-!
# Weighted angle integrals (L3917, L3950)

Linearity and change of coordinates for the Gaussian inverse.
-/

public section

namespace SigmaModel.LiftVectorPatchTools

open Bg Bg.Homotopy Matrix Finset MeasureTheory Set
open scoped Matrix

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
/-- Polynomial jets are preserved under continuous linear precomposition. -/
theorem jets_comp_linear (L : (K → ℝ) →L[ℝ] (I → ℝ))
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    HasPolynomialJets (f ∘ L) := by
  refine ⟨hf.1.comp L.contDiff, fun r => ?_⟩
  obtain ⟨C, k, hC, hb⟩ := hf.2 r
  refine ⟨C * (1 + ‖L‖) ^ k * ‖L‖ ^ r, k, by positivity, fun z => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf.1 _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h := (L.le_opNorm z)
  have hz : 1 + ‖L z‖ ≤ (1 + ‖L‖) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg L, norm_nonneg z]
  calc
    _ ≤ (C * ((1 + ‖L‖) * (1 + ‖z‖)) ^ k) * ‖L‖ ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact (hb _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hz k) hC)
    _ = _ := by rw [mul_pow]; ring

/-- Scalar angle integral with an additional continuous time weight. -/
@[expose] def weightedAngle (P : Matrix I I ℝ) (m : I → ℝ) (w : ℝ → ℝ)
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (i : I) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2), w θ * angleMoment P m z f i θ

theorem weightedAngle_one (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (i : I) :
    weightedAngle P m (fun _ => 1) f z i = gaussianG0 P m f z i := by
  simp [weightedAngle, gaussianG0, angleMoment]

theorem gaussianG1_weighted (P : Matrix I I ℝ) (m : I → ℝ)
    (F : (I → ℝ) → I → ℝ) (hf : ∀ i, HasPolynomialJets (fun x => F x i))
    (z : I → ℝ) (i j : I) :
    gaussianG1 P m F z i j =
      weightedAngle P m Real.cos (fun x => F x j) z i -
      weightedAngle P m Real.cos (fun x => F x i) z j := by
  have h (i j : I) θ := angle_avg_integrable P m z (hf j)
    (coordinateWeight_continuous i) (fun _ ζ => angle_coord_weight_bound i ζ) θ
  have hc (i j : I) := Real.continuous_cos.mul (angleMoment_continuous P m z (hf j) i)
  unfold gaussianG1 wedgeCoeffs weightedAngle angleMoment
  simp_rw [integral_sub (h i j _) (h j i _), mul_sub]
  exact integral_sub (hc i j).integrableOn_Ioc (hc j i).integrableOn_Ioc

private theorem moment_sum (P : Matrix I I ℝ) (m z : I → ℝ)
    (a : K → ℝ) (f : K → (I → ℝ) → ℝ) (hf : ∀ k, HasPolynomialJets (f k))
    (i : I) (θ : ℝ) :
    angleMoment P m z (fun x => ∑ k, a k * f k x) i θ =
      ∑ k, a k * angleMoment P m z (f k) i θ := by
  unfold angleMoment
  simp_rw [mul_sum, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact ae_of_all _ fun ζ => sum_congr rfl fun k _ => by ring
  · intro k _
    exact (angle_avg_integrable P m z (hf k) (coordinateWeight_continuous i)
      (fun _ ζ => angle_coord_weight_bound i ζ) θ).const_mul _

theorem weightedAngle_sum (P : Matrix I I ℝ) (m z : I → ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (a : K → ℝ) (f : K → (I → ℝ) → ℝ)
    (hf : ∀ k, HasPolynomialJets (f k)) (i : I) :
    weightedAngle P m w (fun x => ∑ k, a k * f k x) z i =
      ∑ k, a k * weightedAngle P m w (f k) z i := by
  unfold weightedAngle
  simp_rw [moment_sum P m z a f hf, mul_sum, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact ae_of_all _ fun θ => sum_congr rfl fun k _ => by ring
  · intro k _
    exact ((hw.mul (angleMoment_continuous P m z (hf k) i)).integrableOn_Ioc).const_mul _

end

end SigmaModel.LiftVectorPatchTools
