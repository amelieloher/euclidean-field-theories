module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S1112.Bounds.JumpWeights
public import Phi44Eps.Proofs.S1112.Bounds.VertexWeights
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Signed pair traces and scaling

Paper lines 4494–4496. The bounded cutoff kernel turns the weighted
vertex estimate into the corresponding pair-trace estimate. Dilation
preserves the Jordan decomposition because it is a measurable embedding.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem jordan_map_embedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : SignedMeasure X) (f : X → Y) (hf : MeasurableEmbedding f) :
    (SignedMeasure.toJordanDecomposition (μ.map f)).posPart = μ.toJordanDecomposition.posPart.map f ∧
    (SignedMeasure.toJordanDecomposition (μ.map f)).negPart = μ.toJordanDecomposition.negPart.map f := by
  let j : JordanDecomposition Y := ⟨μ.toJordanDecomposition.posPart.map f, μ.toJordanDecomposition.negPart.map f, hf.mutuallySingular_map μ.toJordanDecomposition.mutuallySingular⟩
  have he : μ.map f = j.toSignedMeasure := by
    have h : μ = signedDiff μ.toJordanDecomposition.posPart μ.toJordanDecomposition.negPart := by rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]; exact μ.toSignedMeasure_toJordanDecomposition.symm
    rw [h, ← show signedDiff (μ.toJordanDecomposition.posPart.map f) (μ.toJordanDecomposition.negPart.map f) = (signedDiff μ.toJordanDecomposition.posPart μ.toJordanDecomposition.negPart).map f from by simpa only [ENNReal.ofReal_one, one_smul] using signedDiff_scale _ _ f hf.measurable (c := 1) zero_le_one]
    rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    rfl
  rw [SignedMeasure.toJordanDecomposition_eq he]
  exact ⟨rfl, rfl⟩

public theorem pairTrace_finite {ε r : ℝ} (hα : 0 ≤ alphaExp ε * cutMass ε r) (P : Measure (Fin 4 → Space)) [IsFiniteMeasure P] : IsFiniteMeasure (pairTrace ε r P) := by
  have hk : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have := finite_configTrace (m := 2) _ hk (cutDensity_upper hα) P
  unfold pairTrace
  infer_instance

public theorem signedPairTrace_eq {ε r : ℝ} (hα : 0 ≤ alphaExp ε * cutMass ε r) (R : SignedMeasure (Fin 4 → Space)) :
    signedPairTrace ε r R = signedDiff (pairTrace ε r R.toJordanDecomposition.posPart) (pairTrace ε r R.toJordanDecomposition.negPart) := by
  have hk : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have := finite_configTrace (m := 2) _ hk (cutDensity_upper hα) R.toJordanDecomposition.posPart
  have := finite_configTrace (m := 2) _ hk (cutDensity_upper hα) R.toJordanDecomposition.negPart
  unfold signedPairTrace signedConfigTrace pairTrace
  symm
  simpa only [ENNReal.ofReal_one, one_smul] using signedDiff_scale _ _ (fun z : Fin 2 → Space => z 0 - z 1) (by fun_prop) (c := 1) zero_le_one

public theorem signedPairTrace_even {ε r : ℝ} (hα : 0 ≤ alphaExp ε * cutMass ε r) (R : SignedMeasure (Fin 4 → Space)) (hR : R.map (fun z => -z) = R) :
    (signedPairTrace ε r R).map (fun x => -x) = signedPairTrace ε r R := by
  have he : MeasurableEmbedding (fun z : Fin 4 → Space => -z) := (MeasurableEquiv.neg _).measurableEmbedding
  obtain ⟨hp, hn⟩ := jordan_map_embedding R _ he
  rw [hR] at hp hn
  have hP := pairTrace_even (ε := ε) (r := r) hp.symm
  have hQ := pairTrace_even (ε := ε) (r := r) hn.symm
  have := pairTrace_finite hα R.toJordanDecomposition.posPart
  have := pairTrace_finite hα R.toJordanDecomposition.negPart
  rw [signedPairTrace_eq hα]
  have hmap := (signedDiff_scale (pairTrace ε r R.toJordanDecomposition.posPart) (pairTrace ε r R.toJordanDecomposition.negPart) (fun x : Space => -x) measurable_neg (c := 1) zero_le_one).symm
  simp only [ENNReal.ofReal_one, one_smul] at hmap
  rw [hmap, show (pairTrace ε r R.toJordanDecomposition.posPart).map (fun x => -x) = _ from hP, show (pairTrace ε r R.toJordanDecomposition.negPart).map (fun x => -x) = _ from hQ]

private theorem pairTrace_dilate (ε : ℝ) {r : ℝ} (hr : 0 < r) (p : ℝ) (P : Measure (Fin 4 → Space)) :
    pairTrace ε r (ENNReal.ofReal (r ^ p) • P.map (fun z i => r • z i)) = ENNReal.ofReal (r ^ (p - alphaExp ε - 3)) • (pairTrace ε 1 P).map (fun x => r • x) := by
  have hk (t : ℝ) : Measurable (cutDensity ε t) := by unfold cutDensity spaceHeatKernel; fun_prop
  have hs (x : Space) : ENNReal.ofReal (cutDensity ε r (r • x)) = ENNReal.ofReal (r ^ (-alphaExp ε - 3)) * ENNReal.ofReal (cutDensity ε 1 x) := by rw [cutDensity_scale ε hr, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  rw [pairTrace, trace_scale (hk r) (hk 1) r _ _ hs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, show p + (-alphaExp ε - 3) = p - alphaExp ε - 3 by ring,
    Measure.map_smul _ (by fun_prop), pairTrace, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  funext z
  simp [smul_sub]

public theorem signedPairTrace_dilate (ε : ℝ) {r : ℝ} (hr : 0 < r) (p : ℝ) (R : SignedMeasure (Fin 4 → Space))
    (hα : 0 ≤ alphaExp ε * cutMass ε r) (hα1 : 0 ≤ alphaExp ε * cutMass ε 1) :
    signedPairTrace ε r (r ^ p • R.map (fun z i => r • z i)) = r ^ (p - alphaExp ε - 3) • (signedPairTrace ε 1 R).map (fun x => r • x) := by
  have hf : MeasurableEmbedding (fun (z : Fin 4 → Space) i => r • z i) := (MeasurableEquiv.smul₀ r hr.ne').measurableEmbedding
  obtain ⟨hp, hn⟩ := jordan_map_embedding R _ hf
  rw [signedPairTrace_eq hα, SignedMeasure.toJordanDecomposition_smul_real, JordanDecomposition.real_smul_posPart_nonneg _ _ (Real.rpow_nonneg hr.le _), JordanDecomposition.real_smul_negPart_nonneg _ _ (Real.rpow_nonneg hr.le _), hp, hn,
    ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  have hc : ((r ^ p : ℝ).toNNReal : ℝ≥0∞) = ENNReal.ofReal (r ^ p) := rfl
  rw [hc, pairTrace_dilate ε hr p, pairTrace_dilate ε hr p, signedPairTrace_eq hα1]
  have := pairTrace_finite hα1 R.toJordanDecomposition.posPart
  have := pairTrace_finite hα1 R.toJordanDecomposition.negPart
  exact signedDiff_scale _ _ _ (by fun_prop) (Real.rpow_nonneg hr.le _)

public theorem signedPairTrace_weight_bound {ε r : ℝ} (hα : 0 ≤ alphaExp ε * cutMass ε r) {K : ℝ} (hK : ∀ x, cutDensity ε r x ≤ K)
    (R : SignedMeasure (Fin 4 → Space)) :
    ∫⁻ x, (spatialMoment x + inverseSquare x) ∂(signedPairTrace ε r R).variation ≤ ENNReal.ofReal K * ∫⁻ z, (ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + (‖z 0 - z 1‖ₑ ^ 2)⁻¹) ∂R.variation := by
  let P := R.toJordanDecomposition.posPart
  let Q := R.toJordanDecomposition.negPart
  have := pairTrace_finite hα P
  have := pairTrace_finite hα Q
  have hvar : (signedPairTrace ε r R).variation ≤ pairTrace ε r P + pairTrace ε r Q := by
    rw [signedPairTrace_eq hα, signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])
  have hw : Measurable (fun x => spatialMoment x + inverseSquare x) := spatialMoment_measurable.add inverseSquare_measurable
  have hk : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have hb (M : Measure (Fin 4 → Space)) : ∫⁻ x, (spatialMoment x + inverseSquare x) ∂pairTrace ε r M ≤ ENNReal.ofReal K * ∫⁻ z, (spatialMoment (z 0 - z 1) + inverseSquare (z 0 - z 1)) ∂M := by
    rw [pairTrace, lintegral_map hw (by fun_prop)]
    refine (lintegral_mono' (configTrace_bound _ hk hK M) le_rfl).trans_eq ?_
    have hme : Measurable (fun z : Fin 2 → Space => spatialMoment (z 0 - z 1) + inverseSquare (z 0 - z 1)) := hw.comp (by fun_prop)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hme (by fun_prop)]
    rfl
  refine (lintegral_mono' hvar le_rfl).trans ?_
  rw [lintegral_add_measure]
  refine (add_le_add (hb P) (hb Q)).trans_eq ?_
  rw [← mul_add, ← lintegral_add_measure, show P + Q = R.variation from R.totalVariation_eq_variation]
  rfl

end Phi44Eps.Proofs.Bounds
