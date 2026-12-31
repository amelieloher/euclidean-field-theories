module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Dilation of cutoff measures, stars and traces

Paper lines 4265 and 4477. Dilation acts on every point of the configuration;
the trace loses the scaling power `α + 3` of the kernel.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem fixedCutCov_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (_hχ : 0 ≤ fixedScaledChi ε) :
    fixedCutCov ε r = ENNReal.ofReal (r ^ alphaExp ε) • (fixedCutCov ε 1).map (fun x => r • x) := by
  simp only [fixedCutCov, Real.one_rpow, mul_one, one_smul, Measure.map_id']
  rw [Measure.map_smul _ (by fun_prop), smul_smul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_comm]

public theorem fixedCutShape_scale (ε : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) (_hχ : 0 ≤ fixedScaledChi ε) :
    fixedCutShape ε n r = ENNReal.ofReal (r ^ (n * alphaExp ε + 3 * (n - 1))) • (fixedCutShape ε n 1).map (fun z i => r • z i) := by
  simp only [fixedCutShape, Real.one_rpow, mul_one, one_smul, Measure.map_id']
  have hm : Measurable (fun (z : Fin (2 * n) → Space) i => r • z i) := by fun_prop
  rw [Measure.map_smul _ hm.aemeasurable, smul_smul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 2
  ring

private theorem pi_smul_const {m : ℕ} (ν : Fin m → Measure Space) [∀ i, IsFiniteMeasure (ν i)] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun i => c • ν i) = c ^ m • Measure.pi ν := by
  have hfin (i : Fin m) : IsFiniteMeasure (c • ν i) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]

public theorem star_scale {m : ℕ} [NeZero m] (ν : Fin m → Measure Space) [∀ i, IsFiniteMeasure (ν i)] (r : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    starConfig (fun i => c • (ν i).map (fun x => r • x)) = c ^ m • (starConfig ν).map (fun z i => r • z i) := by
  rw [starConfig, pi_smul_const _ hc, Measure.map_smul _ (by unfold pinConfig; fun_prop), ← Measure.pi_map_pi (fun i => by fun_prop),
    Measure.map_map (by unfold pinConfig; fun_prop) (by fun_prop), starConfig, Measure.map_map (by fun_prop) (by unfold pinConfig; fun_prop)]
  congr 2
  funext z i
  simp [pinConfig, smul_sub]

public theorem cutDensity_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Space) :
    cutDensity ε r (r • x) = r ^ (-alphaExp ε - 3) * cutDensity ε 1 x := by
  have hk : spaceHeatKernel r (r • x) = r ^ (-(3 : ℝ)) * spaceHeatKernel 1 x := by
    unfold spaceHeatKernel
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have he : (r * ‖x‖) ^ 2 / (4 * r ^ 2) = ‖x‖ ^ 2 / (4 * (1 : ℝ) ^ 2) := by field_simp
    rw [he, one_pow, mul_one, Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_natCast_mul hr.le 2]
    norm_num
    ring
  have hd : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by rw [cutMass, cutMass, Real.one_rpow]; ring
  rw [cutDensity, hk, hd, cutDensity, show -alphaExp ε - 3 = -alphaExp ε + (-3) by ring, Real.rpow_add hr]
  ring

public theorem trace_scale {m : ℕ} {k k' : Space → ℝ} (hk : Measurable k) (hk' : Measurable k')
    (r : ℝ) (c d : ℝ≥0∞) (hscale : ∀ x, ENNReal.ofReal (k (r • x)) = d * ENNReal.ofReal (k' x))
    (μ : Measure (Fin (m + 2) → Space)) :
    configTrace k (c • μ.map (fun z i => r • z i)) = (c * d) • (configTrace k' μ).map (fun z i => r • z i) := by
  apply Measure.ext_of_lintegral _ fun f hf => ?_
  let proj : (Fin (m + 2) → Space) → (Fin m → Space) := fun z i => z (Fin.castAdd 2 i)
  let dil : (Fin (m + 2) → Space) → (Fin (m + 2) → Space) := fun z i => r • z i
  let dil' : (Fin m → Space) → (Fin m → Space) := fun z i => r • z i
  let edge : (Fin (m + 2) → Space) → Space := fun z => z (Fin.natAdd m 0) - z (Fin.natAdd m 1)
  have hproj : Measurable proj := by unfold proj; fun_prop
  have hdil : Measurable dil := by unfold dil; fun_prop
  have hdil' : Measurable dil' := by unfold dil'; fun_prop
  have hedge : Measurable edge := by unfold edge; fun_prop
  have hg : Measurable (fun z => ENNReal.ofReal (k (edge z))) := (hk.comp hedge).ennreal_ofReal
  have hg' : Measurable (fun z => ENNReal.ofReal (k' (edge z))) := (hk'.comp hedge).ennreal_ofReal
  have h1 : Measurable (fun z => f (proj z)) := hf.comp hproj
  have h2 : Measurable (fun z => f (dil' (proj z))) := (hf.comp hdil').comp hproj
  change (∫⁻ y, f y ∂((c • μ.map dil).withDensity fun z => ENNReal.ofReal (k (edge z))).map proj) =
    ∫⁻ y, f y ∂(c * d) • (((μ.withDensity fun z => ENNReal.ofReal (k' (edge z))).map proj).map dil')
  rw [lintegral_map hf hproj, lintegral_withDensity_eq_lintegral_mul _ hg h1, lintegral_smul_measure, smul_eq_mul,
    lintegral_map (hg.mul h1) hdil, lintegral_smul_measure, smul_eq_mul, lintegral_map hf hdil']
  have h3 : Measurable (fun z => f (dil' z)) := hf.comp hdil'
  rw [lintegral_map h3 hproj, lintegral_withDensity_eq_lintegral_mul _ hg' h2]
  have he (z : Fin (m + 2) → Space) : edge (dil z) = r • edge z := by dsimp [edge, dil]; rw [smul_sub]
  have hp (z : Fin (m + 2) → Space) : proj (dil z) = dil' (proj z) := rfl
  simp only [Pi.mul_apply, he, hp, hscale, mul_assoc]
  have hm : Measurable (fun z => ENNReal.ofReal (k' (edge z)) * f (dil' (proj z))) := hg'.mul h2
  rw [lintegral_const_mul d hm]

public theorem signedDiff_scale {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : X → Y) (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    signedDiff (ENNReal.ofReal c • μ.map f) (ENNReal.ofReal c • ν.map f) = c • (signedDiff μ ν).map f := by
  have hμ : IsFiniteMeasure (ENNReal.ofReal c • μ.map f) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hν : IsFiniteMeasure (ENNReal.ofReal c • ν.map f) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply VectorMeasure.ext
  intro E hE
  rw [signedDiff_apply _ _ hE, smul_apply, VectorMeasure.map_apply _ hf hE, signedDiff_apply _ _ (hf hE)]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, Measure.map_apply hf hE]
  ring

end Phi44Eps.Proofs.Bounds
