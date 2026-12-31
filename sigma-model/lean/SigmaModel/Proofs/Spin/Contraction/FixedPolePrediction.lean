module

public import SigmaModel.Proofs.Spin.Contraction.FixedPoleCoordinates
public import SigmaModel.Proofs.Spin.Contraction.FixedPoleTest

/-!
# The derivative of the realized auxiliary predictor

L3338–L3343 and L3456. The derivative of the prediction along an affine
fixed-pole output chart variation is the expectation of the source
derivative minus the covariance with the joint potential derivative.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg Filter
open scoped Topology

noncomputable section

variable {L r n : ℕ} [NeZero L]

/-- The actual prediction acts linearly on chart coordinates. -/
def coordinatePrediction (D : SpinAuxiliary L r n) : FixedPoleOut L r n →L[ℝ] Src L r n :=
  ContinuousLinearMap.pi fun x => ∑ y : (spinAux L r).Grp 1,
    D.ops.pred x.1 y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (y, x.2)

theorem coordinatePrediction_apply (D : SpinAuxiliary L r n) (w : FixedPoleOut L r n)
    (x : (spinAux L r).Grp 0 × Fin n) :
    coordinatePrediction D w x = ∑ y, D.ops.pred x.1 y * w (y, x.2) := by
  simp [coordinatePrediction, smul_eq_mul]

/-- The realized fixed-pole derivative formula at an arbitrary plateau output. -/
theorem fixedPole_predict_derivative (D : SpinAuxiliary L r n) (g : StepGrid)
    (e : Sph n) (w h : (spinAux L r).Grp 1 → Amb n)
    (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (hw₀ : w 0 = 0) (hh₀ : h 0 = 0) (hw : ∀ y, ‖w y‖ < D.σ ^ 20)
    (ht : ∀ y, inner ℝ (e : Amb n) (w y) = 0)
    (ht' : ∀ y, inner ℝ (e : Amb n) (h y) = 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ((spinAux L r).Grp 0 → Amb n) → E) (hf : ContDiff ℝ 1 f)
    (hC : (spinCovCoords n D.ops.cov).PosDef)
    (hW : ContDiff ℝ 1 (D.reducedPotential g e))
    {B R : ℝ} (hR : ‖(fun j : (spinAux L r).Grp 1 × Fin n => w j.1 j.2)‖ < R)
    (hB : ∀ z v, ‖v‖ ≤ R →
      |D.reducedPotential g e (z, v)| + ‖fderiv ℝ (D.reducedPotential g e) (z, v)‖ ≤ B) :
    let w₀ : FixedPoleOut L r n := fun j => w j.1 j.2
    let h₀ : FixedPoleOut L r n := fun j => h j.1 j.2
    let P := coordinatePrediction D
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (P w₀)
      (fun z => D.reducedPotential g e (z, w₀))
    let F := fun z => f (ambientConfig (spinChartReadAmbient e (spinNoise D.b) D.σ z))
    let dW := fun z => fderiv ℝ (D.reducedPotential g e) (z, w₀) (P h₀, h₀)
    let d := fun z => fderiv ℝ F z (P h₀)
    IsProbabilityMeasure μ ∧ Integrable dW μ ∧ Integrable F μ ∧ Integrable d μ ∧
      Integrable (fun z => (dW z - ∫ y, dW y ∂μ) • F z) μ ∧
      HasDerivAt
        (fun t : ℝ => D.predict g (fun q => f (ambientConfig q)) (D.outputAt e (w₀ + t • h₀)))
        ((∫ z, d z ∂μ) - (∫ z, (dW z - ∫ y, dW y ∂μ) • F z ∂μ)) 0 := by
  intro w₀ h₀ P μ F dW d
  obtain ⟨hF, hfB⟩ := chart_source_bounded e hσ hg f hf
  obtain ⟨hprob, hdW, hFi, hdi, hcov, hder⟩ :=
    fixedPole_tilted_differential (spinCovCoords n D.ops.cov) P
      (D.reducedPotential g e) F w₀ h₀ hC hW hF hfB hR hB
  refine ⟨hprob, hdW, hFi, hdi, hcov, hder.congr_of_eventuallyEq ?_⟩
  have he := outputAt_affine_coords D e w h hσ hg₀ (hg.trans_lt (by norm_num))
    hw₀ hh₀ hw ht ht'
  filter_upwards [he] with t ht
  let V := D.outputAt e (w₀ + t • h₀)
  have hcoords : D.coords V = w + t • h := ht
  have hmean : D.mean V = P (w₀ + t • h₀) := by
    funext x
    unfold SpinAuxiliary.mean
    rw [hcoords, coordinatePrediction_apply]
    rfl
  have hpole : V 0 = e := by simp [V, SpinAuxiliary.outputAt]
  rw [predict_with_reduced_potential D g (fun q => f (ambientConfig q)) V e _ rfl,
    hmean, hpole]

end

end SigmaModel.SpinContraction
