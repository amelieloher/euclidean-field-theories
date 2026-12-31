module

public import SigmaModel.Proofs.Spin.Source.HarmonicVariance
public import SigmaModel.Proofs.Spin.Source.LeadingPolynomials

/-!
# Gaussian means of the leading harmonic coefficients
L3489–L3500. The first coefficient has the row of the Gaussian mean,
and the second differs from the corresponding deterministic coefficient
by the scalar harmonic variance correction.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinActionExpansion

/-- A continuous linear observable has the Gaussian mean obtained by
evaluating it at the deterministic mean array. -/
theorem gaussian_linear_mean {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Matrix I I ℝ) (m : I → ℝ) (L : (I → ℝ) →L[ℝ] E) :
    (∫ z, L z ∂gaussianCoords m P) = L m := by
  let μ := gaussianCoords m P
  have hi : Integrable (id : (I → ℝ) → I → ℝ) μ :=
    Homotopy.gaussian_integrable_of_growth continuous_id m P (C := 1) (k := 1) fun z => by
      simp
  have hm : (∫ z, id z ∂μ) = m := by
    funext i
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
    change π (∫ z, id z ∂μ) = m i
    rw [← π.integral_comp_comm hi]
    exact gaussian_coordinate_mean P m i
  change (∫ z, L (id z) ∂μ) = L m
  rw [L.integral_comp_comm hi, hm]

/-- The scalar row followed by the tangent projection is a continuous linear map. -/
noncomputable def projectedRowCLM {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) (p : X → ℝ) : (X × Fin n → ℝ) →L[ℝ] Amb n :=
  (chartTangentCLM e).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin n =>
        ∑ x, p x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X × Fin n => ℝ) (x,j)))

theorem projectedRowCLM_apply {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) (p : X → ℝ) (z : X × Fin n → ℝ) :
    projectedRowCLM e p z = spinProj e (WithLp.toLp 2 (coordinateRow p z)) := by
  unfold projectedRowCLM
  rw [ContinuousLinearMap.comp_apply, chartTangentCLM_apply]
  congr 1
  ext j
  simp [coordinateRow]

/-- The first and second polynomial means used in the source expansion. -/
theorem expected_harmonic_leading {X : Type} [Fintype X] [DecidableEq X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (p : X → ℝ) (hp : ∑ x, p x = 1)
    (A₁ : (Fin l → Fin n) → (Fin 1 → X × Fin n) → ℝ)
    (A₂ : (Fin l → Fin n) → (Fin 2 → X × Fin n) → ℝ)
    (hA₁ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₁ j) z = spinHarmonicJet (l := l) e σ p 1 z j)
    (hA₂ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₂ j) z = spinHarmonicJet (l := l) e σ p 2 z j)
    (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef) (m : X × Fin n → ℝ) :
    let μ := gaussianCoords m (spinCovCoords n C)
    let v := ∑ x, ∑ y, p x * C x y * p y
    (∫ z, vectorWickEval A₁ z ∂μ) = vectorWickEval A₁ m ∧
      (∫ z, vectorWickEval A₂ z ∂μ) = vectorWickEval A₂ m -
        (v * ((l : ℝ) * (l + n - 2)) / 2) • harmonic l (e : Amb n) := by
  intro μ v
  let L := projectedRowCLM e p
  have H := harmonic_polynomial_first_two (l := l) hn hl e σ hσ p hp A₁ A₂ hA₁ hA₂
  have h₁ (z : X × Fin n → ℝ) : vectorWickEval A₁ z =
      ((fderiv ℝ (harmonic l) (e : Amb n)).comp L) z := by
    rw [(H z).1, ContinuousLinearMap.comp_apply, projectedRowCLM_apply]
  constructor
  · simp_rw [h₁]
    exact gaussian_linear_mean _ m _
  · simp_rw [fun z => (H z).2]
    exact harmonic_row_variance hn hl e C hP m p

end SigmaModel.SpinSource
