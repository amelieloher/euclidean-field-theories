module

public import SigmaModel.Proofs.Spin.Source.ScalarTaylor
public import SigmaModel.Proofs.Spin.Source.LeadingDerivative
public import SigmaModel.Proofs.Spin.Source.ScalarMoments

/-!
# Scalar first and second coefficients of the free prediction
L3481–L3482 and L3496–L3498. The sole variance correction is the trace
of the harmonic Hessian, and its mean-translation derivative vanishes.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinActionExpansion

/-- Tensor coefficient polynomials are integrable under every free coordinate law. -/
theorem vectorWickEval_integrable {I : Type} [Fintype I] [DecidableEq I] {n l m : ℕ}
    (A : (Fin l → Fin n) → (Fin m → I) → ℝ) (u : I → ℝ) (P : Matrix I I ℝ) :
    Integrable (vectorWickEval A) (gaussianCoords u P) := by
  have hA (z : I → ℝ) : vectorWickEval A z =
      ∑ j, spinWickEval (A j) z • (EuclideanSpace.single j 1 : Tensor n l) := by
    ext j
    simp [vectorWickEval, EuclideanSpace.single, Pi.single_apply]
  rw [show vectorWickEval A = fun z => ∑ j,
      spinWickEval (A j) z • (EuclideanSpace.single j 1 : Tensor n l) from funext hA]
  exact integrable_finsetSum _ fun j _ => (wickEval_integrable (A j) P u).smul_const _

/-- The scalar leading terms expressed through a common pair of tangent row readouts. -/
theorem scalar_leading_readout {X : Type} [Fintype X] {n l : ℕ}
    {e : Sph n} {σ : ℝ} {p : X → ℝ} {L : Tensor n l →L[ℝ] ℝ}
    (J : ScalarChartJet e σ p L) (hn : 2 ≤ n) (hl : 1 ≤ l) (hσ : 0 < σ)
    (hp : ∑ x, p x = 1) (z h : X × Fin n → ℝ) :
    let R := projectedRowCLM e p
    let A := fderiv ℝ (harmonic l) (e : Amb n)
    let B := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)
    spinWickEval (J.scalar 1) z = L (A (R z)) ∧
    spinWickEval (J.scalar 2) z = L (B (R z) (R z)) ∧
    fderiv ℝ (spinWickEval (J.scalar 1)) z h = L (A (R h)) ∧
    fderiv ℝ (spinWickEval (J.scalar 2)) z h =
      L (B (R h) (R z) + B (R z) (R h)) := by
  intro R A B
  have H w := harmonic_polynomial_first_two hn hl e σ hσ p hp (J.tensor 1) (J.tensor 2)
    (J.tensorEq 1) (J.tensorEq 2) w
  have h₁ : spinWickEval (J.scalar 1) = L.comp (A.comp R) := by
    funext w
    rw [J.scalarEq, (H w).1]
    simp [ContinuousLinearMap.comp_apply, R, A, projectedRowCLM_apply]
  let Q := B.bilinearComp R R
  have h₂ : spinWickEval (J.scalar 2) = L ∘ (fun w => Q w w) := by
    funext w
    rw [J.scalarEq, (H w).2]
    change L ((1 / 2 : ℝ) • _) = L (B (R w) (R w))
    simp [R, B, projectedRowCLM_apply]
  refine ⟨congrFun h₁ z, congrFun h₂ z, ?_, ?_⟩
  · rw [h₁, ContinuousLinearMap.fderiv]
    rfl
  · rw [h₂, fderiv_comp z L.differentiableAt
      (by exact (Q.hasFDerivAt.clm_apply (hasFDerivAt_id z)).differentiableAt),
      L.fderiv, ContinuousLinearMap.comp_apply, quadratic_direction]
    rfl

/-- The mean and translation derivative of each of the first two projected coefficients. -/
theorem scalar_expected_leading {X : Type} [Fintype X] [DecidableEq X] {n l : ℕ}
    {e : Sph n} {σ : ℝ} {p : X → ℝ} {L : Tensor n l →L[ℝ] ℝ}
    (J : ScalarChartJet e σ p L) (hn : 2 ≤ n) (hl : 1 ≤ l) (hσ : 0 < σ)
    (hp : ∑ x, p x = 1) (C : X → X → ℝ)
    (hP : (spinCovCoords n C).PosSemidef) (u h : X × Fin n → ℝ) :
    let μ := gaussianCoords u (spinCovCoords n C)
    let v := ∑ x, ∑ y, p x * C x y * p y
    (∫ z, spinWickEval (J.scalar 1) z ∂μ) = spinWickEval (J.scalar 1) u ∧
    (∫ z, spinWickEval (J.scalar 2) z ∂μ) = spinWickEval (J.scalar 2) u -
      (v * ((l : ℝ) * (l + n - 2)) / 2) * L (harmonic l (e : Amb n)) ∧
    (∫ z, fderiv ℝ (spinWickEval (J.scalar 1)) z h ∂μ) =
      fderiv ℝ (spinWickEval (J.scalar 1)) u h ∧
    (∫ z, fderiv ℝ (spinWickEval (J.scalar 2)) z h ∂μ) =
      fderiv ℝ (spinWickEval (J.scalar 2)) u h := by
  intro μ v
  have H := expected_harmonic_leading hn hl e σ hσ p hp (J.tensor 1) (J.tensor 2)
    (J.tensorEq 1) (J.tensorEq 2) C hP u
  have H₁ := L.integral_comp_comm (vectorWickEval_integrable (J.tensor 1) u (spinCovCoords n C))
  have H₂ := L.integral_comp_comm (vectorWickEval_integrable (J.tensor 2) u (spinCovCoords n C))
  have he₁ : (∫ z, spinWickEval (J.scalar 1) z ∂μ) = spinWickEval (J.scalar 1) u := by
    simp_rw [J.scalarEq]
    exact H₁.trans (congrArg L H.1)
  have he₂ : (∫ z, spinWickEval (J.scalar 2) z ∂μ) = spinWickEval (J.scalar 2) u -
      (v * ((l : ℝ) * (l + n - 2)) / 2) * L (harmonic l (e : Amb n)) := by
    simp_rw [J.scalarEq]
    rw [H₂, H.2, map_sub, map_smul, smul_eq_mul]
  let R := projectedRowCLM e p
  let A := fderiv ℝ (harmonic l) (e : Amb n)
  let B := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)
  let Q := B.bilinearComp R R
  let D := L.comp (Q h + Q.flip h)
  have H' (z : X × Fin n → ℝ) := scalar_leading_readout J hn hl hσ hp z h
  refine ⟨he₁, he₂, ?_, ?_⟩
  · simp_rw [fun z => (H' z).2.2.1]
    simp
  · have he (z : X × Fin n → ℝ) :
        fderiv ℝ (spinWickEval (J.scalar 2)) z h = D z := by
      rw [(H' z).2.2.2]
      rfl
    simp_rw [he]
    exact gaussian_linear_mean _ u D

end SigmaModel.SpinSource
