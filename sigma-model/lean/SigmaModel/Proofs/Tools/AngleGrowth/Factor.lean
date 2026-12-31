module

public import SigmaModel.Proofs.Tools.AngleGrowth.Parameters
public import SigmaModel.Proofs.Lift.GaussianCompare.AngleJets

/-!
A smooth sampled covariance factor on a fixed positive spectral interval, using the
binomial factor of L3952–L3965. Use it to discharge the covariance law and factor jet
premises of the parameter-dependent angle growth estimates, or apply the spectral
versions directly to entrywise covariance jets.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace SigmaModel.Tools

open Bg LiftFlatScore

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The continuous linear map from the standard Euclidean sample to ordinary coordinates. -/
@[expose] def gaussianSampleFactor (C : ℝ) (P : Matrix I I ℝ) :
    EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap.comp
    (LiftGaussianCompareAnalysis.covarianceFactor C
      (LiftGaussianCompareAnalysis.matrixOperator P))

/-- The sample factor has the centered Gaussian law of its matrix on the spectral interval. -/
theorem gaussianSampleFactor_law [Nonempty I] {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) {P : Matrix I I ℝ} (hP : MatrixInSpectralInterval c C P) :
    (stdGaussian (EuclideanSpace ℝ I)).map (gaussianSampleFactor C P) =
      gaussianCoords 0 P := by
  unfold gaussianCoords multivariateGaussian gaussianSampleFactor
  rw [LiftGaussianCompareAnalysis.matrixOperator_apply,
    LiftGaussianCompareAnalysis.covarianceFactor_toEuclideanCLM hc hcC hP,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]
  rfl

omit [DecidableEq I] in
private theorem toCoords_norm :
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (PiLp.norm_apply_le x)

/-- Finite jets of the sample factor from jets of the covariance in Euclidean operator norm. -/
theorem gaussianSampleFactor_operator_jet {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : E → Matrix I I ℝ) (w : E) (T : ℝ), 1 ≤ T →
      MatrixInSpectralInterval c C (P w) →
      JetAt r (LiftGaussianCompareAnalysis.matrixOperator ∘ P) w T →
      JetAt r (fun y => gaussianSampleFactor C (P y)) w (K * T ^ r) := by
  obtain ⟨K, hK, hfact⟩ := LiftGaussianCompareAnalysis.factorJets hc hcC r
  refine ⟨r.factorial * K, by positivity, ?_⟩
  intro I _ _ _ E _ _ P w T hT hP hjet
  have hspec := LiftGaussianCompareAnalysis.matrixOperator_spectrum hc hcC hP
  have h := hfact (LiftGaussianCompareAnalysis.matrixOperator (P w)) hspec.1 hspec.2
  have h' : JetAt r (LiftGaussianCompareAnalysis.covarianceFactor C)
      ((LiftGaussianCompareAnalysis.matrixOperator ∘ P) w) K := ⟨h.1, h.2⟩
  have hcomp := hjet.comp h'
  rw [max_eq_right hT] at hcomp
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap
  let F := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ I) (EuclideanSpace ℝ I) (I → ℝ) L
  have hF : ‖F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro B
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
    intro x
    calc
      ‖F B x‖ = ‖L (B x)‖ := rfl
      _ ≤ ‖B x‖ := (L.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) toCoords_norm)
      _ ≤ _ := B.le_opNorm x
  refine (hcomp.map F).mono ?_
  exact mul_le_of_le_one_left (by positivity) hF

/-- Finite jets of the sample factor from entrywise covariance jets and the coordinate count. -/
theorem gaussianSampleFactor_matrix_jet {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : E → Matrix I I ℝ) (w : E) (T : ℝ), 1 ≤ T →
      MatrixInSpectralInterval c C (P w) → JetAt r P w T →
      JetAt r (fun y => gaussianSampleFactor C (P y)) w
        (K * (((Fintype.card I : ℝ) ^ 2) * T) ^ r) := by
  obtain ⟨K, hK, h⟩ := gaussianSampleFactor_operator_jet hc hcC r
  refine ⟨K, hK, ?_⟩
  intro I _ _ _ E _ _ P w T hT hP hjet
  have hcard : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine h P w _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcard) hT) hP ?_
  exact (hjet.map LiftGaussianCompareAnalysis.matrixOperator).mono
    (mul_le_mul_of_nonneg_right LiftGaussianCompareAnalysis.matrixOperator_norm_le
      (zero_le_one.trans hT))

open Set

end

end SigmaModel.Tools

