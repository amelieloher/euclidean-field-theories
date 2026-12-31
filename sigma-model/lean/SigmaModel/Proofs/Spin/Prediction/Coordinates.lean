module

public import SigmaModel.Proofs.Spin.Prediction.PredictorBound
public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput

/-!
# Scalar coordinates of the prediction
L3317 and L3537. The scalar divergence theorem applies to each coordinate
of the tensor, with the same derivative bound.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped ENNReal Matrix

theorem coordinate_test {S : Finset Lattice} {n l : ℕ}
    (F : (S → Amb n) → Tensor n l) (hF : SpinCOne F) (I : Fin l → Fin n) :
    SpinCOne (fun q => F q I) ∧ ∀ (q : Config S n) y,
      spinSiteDeriv (fun v => F v I) q y ≤ spinSiteDeriv F q y := by
  obtain ⟨U,hU,hdiff,hmem⟩ := hF
  let π := EuclideanSpace.proj (𝕜 := ℝ) I
  have hπ : ContDiff ℝ 1 π := π.contDiff
  refine ⟨⟨U,hU,hπ.comp_contDiffOn hdiff,hmem⟩,?_⟩
  intro q y
  have hd : DifferentiableAt ℝ F (ambientConfig q) :=
    (hdiff.differentiableOn (by norm_num) _ (hmem q)).differentiableAt
      (hU.mem_nhds (hmem q))
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  apply le_trans _ (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le ht le_rfl)))
  apply ENNReal.ofReal_le_ofReal
  change ‖fderiv ℝ (π ∘ F) (ambientConfig q) (Pi.single y v)‖ ≤ _
  rw [fderiv_comp _ π.differentiableAt hd, π.fderiv]
  exact PiLp.norm_apply_le _ _

theorem predict_coordinate {L r n l : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (o : Lattice)
    (F : (S → Amb n) → Tensor n l) (hF : SpinCOne F)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (I : Fin l → Fin n) (V : Config ((spinAux L r).Grp 1) n) :
    D.predict g (fun q => F (fun x => q (SpinContraction.inputLabel g o x.1)) I) V =
      D.predict g (fun q => F (fun x => q (SpinContraction.inputLabel g o x.1))) V I := by
  let X := spinAux L r
  let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
  let q : ((X.Grp 0 × Fin n) → ℝ) → Config S n := fun z x =>
    spinChartReadAmbient (SpinAuxiliary.pole (L := L) (r := r) V)
      (spinNoise D.b) D.σ z (SpinContraction.inputLabel g o x.1)
  have : IsFiniteMeasure μ := by dsimp [μ,spinChartLaw]; infer_instance
  have hread := SpinOutput.chart_readout_measurable (X := X.Grp 0)
    (SpinAuxiliary.pole (L := L) (r := r) V) hg hσ hsmall
  have hq : Measurable q := Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp hread
  have hc := continuous_config hF
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hint : Integrable (fun z => F (ambientConfig (q z))) μ :=
    Integrable.mono' (integrable_const B) (hc.measurable.comp hq).aestronglyMeasurable
      (ae_of_all _ fun z => hB _ (Set.mem_univ _))
  let π := EuclideanSpace.proj (𝕜 := ℝ) I
  change (∫ z, π (F (ambientConfig (q z))) ∂μ) =
    π (∫ z, F (ambientConfig (q z)) ∂μ)
  exact π.integral_comp_comm hint

end SigmaModel.SpinPredictionBounds
