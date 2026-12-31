module

public import SigmaModel.Proofs.Spin.Contraction.FixedPolePrediction
public import SigmaModel.Proofs.Spin.Contraction.OutputCurve
public import SigmaModel.Proofs.Spin.Contraction.AmbientOutput

/-!
# Derivative of the smooth auxiliary prediction

L3439–L3456. Combine the exact fixed-pole moment formula with the graph
curve representing an arbitrary admissible tangent variation.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped RealInnerProductSpace

noncomputable section

variable {L r n : ℕ} [NeZero L]

/-- The moment formula is the ambient derivative in the prescribed tangent direction. -/
theorem auxiliary_predict_derivative (D : SpinAuxiliary L r n) (g : StepGrid)
    (V : Config ((spinAux L r).Grp 1) n) (u : (spinAux L r).Grp 1 → Amb n)
    (hu₀ : u 0 = 0) (ht : ∀ y, inner ℝ (V y : Amb n) (u y) = 0)
    (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (hV : ∀ y, 0 < inner ℝ (V 0 : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖D.coords V y‖ < D.σ ^ 20)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ((spinAux L r).Grp 0 → Amb n) → E) (hf : ContDiff ℝ 1 f)
    (Q : ((spinAux L r).Grp 1 → Amb n) → E)
    (hQ : ContDiffOn ℝ 1 Q nonzeroOutput)
    (hread : ∀ V, Q (ambientConfig V) = D.predict g (fun q => f (ambientConfig q)) V)
    (hC : (spinCovCoords n D.ops.cov).PosDef)
    (hW : ContDiff ℝ 1 (D.reducedPotential g (V 0)))
    {B R : ℝ} (hR : ‖(fun j : (spinAux L r).Grp 1 × Fin n => D.coords V j.1 j.2)‖ < R)
    (hB : ∀ z v, ‖v‖ ≤ R →
      |D.reducedPotential g (V 0) (z, v)| +
        ‖fderiv ℝ (D.reducedPotential g (V 0)) (z, v)‖ ≤ B) :
    let e := V 0
    let h := fun y => (spinNoise D.b)⁻¹ • spinProj (e : Amb n) (u y)
    let w₀ : FixedPoleOut L r n := fun j => D.coords V j.1 j.2
    let h₀ : FixedPoleOut L r n := fun j => h j.1 j.2
    let P := coordinatePrediction D
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V)
      (fun z => D.reducedPotential g e (z, w₀))
    let F := fun z => f (ambientConfig (spinChartReadAmbient e (spinNoise D.b) D.σ z))
    let dW := fun z => fderiv ℝ (D.reducedPotential g e) (z, w₀) (P h₀, h₀)
    let d := fun z => fderiv ℝ F z (P h₀)
    IsProbabilityMeasure μ ∧ Integrable dW μ ∧ Integrable F μ ∧ Integrable d μ ∧
      Integrable (fun z => (dW z - ∫ y, dW y ∂μ) • F z) μ ∧
      fderiv ℝ Q (ambientConfig V) u =
        (∫ z, d z ∂μ) - (∫ z, (dW z - ∫ y, dW y ∂μ) • F z ∂μ) := by
  intro e h w₀ h₀ P μ F dW d
  have he : ‖(e : Amb n)‖ = 1 := by simp [e]
  have htan (v : Amb n) : inner ℝ (e : Amb n) (spinProj (e : Amb n) v) = 0 := by
    simp [spinProj, inner_sub_right, real_inner_smul_right, he]
  have hw₀ : D.coords V 0 = 0 := by
    unfold SpinAuxiliary.coords SpinAuxiliary.pole
    simp [spinProj]
  have hh₀ : h 0 = 0 := by simp [h, hu₀, spinProj]
  have hwTan (y : (spinAux L r).Grp 1) : inner ℝ (e : Amb n) (D.coords V y) = 0 := by
    change inner ℝ (e : Amb n) ((spinNoise D.b)⁻¹ • spinProj e (V y : Amb n)) = 0
    rw [real_inner_smul_right, htan, mul_zero]
  have hhTan (y : (spinAux L r).Grp 1) : inner ℝ (e : Amb n) (h y) = 0 := by
    dsimp only [h]
    rw [real_inner_smul_right, htan, mul_zero]
  have hmean : P w₀ = D.mean V := by
    funext j
    rw [coordinatePrediction_apply]
    rfl
  obtain ⟨hProb, hWi, hFi, hdi, hcov, hder⟩ :=
    fixedPole_predict_derivative D g e (D.coords V) h hσ hg₀ hg hw₀ hh₀ hw hwTan hhTan
      f hf hC hW hR hB
  have hcurve := outputAt_tangent_curve D V u hu₀ ht hσ hg₀ hg hV hw
  have hpoint : D.outputAt e w₀ = V :=
    outputAt_of_coords D V hσ hg₀ (hg.trans_lt (by norm_num)) (fun y => (hV y).le)
      (fun y => (hw y).le)
  have hzero : ambientConfig (D.outputAt e (w₀ + (0 : ℝ) • h₀)) = ambientConfig V := by
    rw [zero_smul, add_zero, hpoint]
  have hmem : ambientConfig V ∈ nonzeroOutput :=
    fun y => norm_ne_zero_iff.mp (by simp [ambientConfig])
  have hdiff := (hQ.contDiffAt (nonzeroOutput_open.mem_nhds hmem)).differentiableAt (by simp)
  have hh := hdiff.hasFDerivAt
  rw [← hzero] at hh
  have hactual := hh.comp_hasDerivAt 0 hcurve
  have H : HasDerivAt (fun t : ℝ => D.predict g (fun q => f (ambientConfig q))
      (D.outputAt e (w₀ + t • h₀))) (fderiv ℝ Q (ambientConfig V) u) 0 := by
    rw [hzero] at hactual
    refine hactual.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun t => (hread _).symm
  have heq := H.unique hder
  rw [hmean] at hProb hWi hFi hdi hcov heq
  exact ⟨hProb, hWi, hFi, hdi, hcov, heq⟩

end

end SigmaModel.SpinContraction
