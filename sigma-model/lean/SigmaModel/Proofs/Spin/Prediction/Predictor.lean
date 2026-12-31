module

public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Defs.Spin.Divergence
public import SigmaModel.Proofs.Spin.Output.Readout

/-!
# Auxiliary integration of the cutoff test
L3522–L3524. The normalized local integral is linear on smooth bounded tests.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped Matrix

theorem continuous_config {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {F : (I → Amb n) → E}
    (hF : SpinCOne F) : Continuous (fun q : Config I n => F (ambientConfig q)) := by
  obtain ⟨U, _, hdiff, hmem⟩ := hF
  exact hdiff.continuousOn.comp_continuous (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)) hmem

theorem predictOn_add {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (o : Lattice) (Y : S')
    (f h : (S → Amb n) → Tensor n l) (hf : SpinCOne f) (hh : SpinCOne h)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (V : Config S' n) :
    D.predictOn g o Y (fun q => f q + h q) V =
      D.predictOn g o Y f V + D.predictOn g o Y h V := by
  classical
  let X := spinAux L r
  let V' : Config (X.Grp 1) n := fun y =>
    if h : g.index o + (X.per 1).lift y ∈ S' then V ⟨_, h⟩ else V Y
  let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V') (D.potential g V')
  let q : ((X.Grp 0 × Fin n) → ℝ) → Config S n := fun z x =>
    spinChartReadAmbient (SpinAuxiliary.pole (L := L) (r := r) V')
      (spinNoise D.b) D.σ z ((X.per 0).proj (x.1 - g.mat *ᵥ g.index o))
  have : IsFiniteMeasure μ := by dsimp [μ, spinChartLaw]; infer_instance
  have hread : Measurable (spinChartReadAmbient (X := X.Grp 0)
      (SpinAuxiliary.pole (L := L) (r := r) V') (spinNoise D.b) D.σ) :=
    SpinOutput.chart_readout_measurable _ hg hσ hsmall
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro x
    exact (measurable_pi_apply _).comp hread
  have hint (F : (S → Amb n) → Tensor n l) (hF : SpinCOne F) :
      Integrable (fun z => F (ambientConfig (q z))) μ := by
    have hc := continuous_config hF
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.mono' (integrable_const B) ((hc.measurable.comp hq).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => hB _ (Set.mem_univ _)
  change (∫ z, f (ambientConfig (q z)) + h (ambientConfig (q z)) ∂μ) = _
  exact integral_add (hint f hf) (hint h hh)

end SigmaModel.SpinPredictionBounds
