module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Bounds.Vertex
import Phi44Eps.Proofs.S1112.Bounds.VertexWeights
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S1112.Bounds.SpreadKernel
import Phi44Eps.Proofs.S1112.Bounds.VertexDuhamelFourier
import Phi44Eps.Proofs.S1112.Bounds.VertexDuhamelMeasure
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S9.LinearLoss.Laws
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second-order total variation of the vertex defect

Paper lines 4473–4480. The contribution of the initial cutoff is lost by
Lemma 12.3, and the same loss of memory makes the forcing integrable at zero.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Bounds

private theorem dilated_first_moment {t p : ℝ} (ht : 0 < t) (μ : SignedMeasure (Fin 4 → Space)) :
    ∫⁻ z, ENNReal.ofReal (1 + configDiam z / t) ∂(t ^ p • μ.map (fun z i => t • z i)).variation =
      ENNReal.ofReal (t ^ p) * ∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂μ.variation := by
  have he : MeasurableEmbedding (fun (z : Fin 4 → Space) i => t • z i) := (MeasurableEquiv.smul₀ t ht.ne').measurableEmbedding
  have hm : Measurable (fun z : Fin 4 → Space => ENNReal.ofReal (1 + configDiam z / t)) := ((continuous_const.add (KernelNorm.continuous_configDiam.div_const t)).measurable).ennreal_ofReal
  rw [VectorMeasure.variation_smul, ← Measure.coe_nnreal_smul, ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), he.variation_map, lintegral_smul_measure, smul_eq_mul, lintegral_map hm he.measurable]
  simp_rw [LinearLoss.configDiam_smul ht, mul_div_cancel_left₀ _ ht.ne']

private theorem first_weight_le (z : Fin 4 → Space) : ENNReal.ofReal (1 + configDiam z) ≤ 2 * ENNReal.ofReal (1 + configDiam z ^ 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (configDiam z - 1)])

private theorem defect_first_moment_finite {ε : ℝ} [IsFiniteMeasure (fixedCutCov ε 1)] [IsFiniteMeasure (fixedCutShape ε 2 1)]
    {C : ℝ} (hP : ∫⁻ x, spatialMoment x ∂fixedCutCov ε 1 ≤ ENNReal.ofReal C)
    (hV : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutShape ε 2 1 ≤ ENNReal.ofReal (C * ε)) :
    (∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂(vertexDefect ε 1).variation) ≠ ∞ := by
  let c := ENNReal.ofReal (6 * fixedCoupling ε)
  have hStar : IsFiniteMeasure (fixedCutStar ε 1) := by unfold fixedCutStar starConfig; infer_instance
  have : IsFiniteMeasure (c • fixedCutStar ε 1) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hv : (vertexDefect ε 1).variation ≤ fixedCutShape ε 2 1 + c • fixedCutStar ε 1 := by
    rw [vertexDefect, Real.one_rpow, mul_one, signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])
  have hs : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutStar ε 1 ≤ 16 * ENNReal.ofReal C ^ 4 := by
    simpa only [fixedCutStar, Fin.prod_const] using star_polynomial_bound (fun _ => fixedCutCov ε 1) (fun _ => ENNReal.ofReal C) (fun _ => hP)
  have hme : Measurable (fun z : Fin 4 → Space => ENNReal.ofReal (1 + configDiam z ^ 2)) := (continuous_const.add (KernelNorm.continuous_configDiam.pow 2)).measurable.ennreal_ofReal
  refine ne_top_of_le_ne_top (show 2 * (ENNReal.ofReal (C * ε) + c * (16 * ENNReal.ofReal C ^ 4)) ≠ ∞ by dsimp [c]; finiteness) ?_
  refine (lintegral_mono' hv first_weight_le).trans ?_
  rw [lintegral_const_mul _ hme, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul' le_rfl (add_le_add hV (mul_le_mul' le_rfl hs))

private theorem memory_scaled {ε t p C M : ℝ} (ht : 0 < t) (_ht' : t < 1) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    {μ : SignedMeasure (Fin 4 → Space)} (hm : ∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂μ.variation ≤ ENNReal.ofReal M)
    (hmem : ∀ μ : SignedMeasure (Fin 4 → Space), μ univ = 0 →
      (displaceAll (spreadLaw ε t 1) μ).variation univ ≤ ENNReal.ofReal (C * (1 / t) ^ (4 * alphaExp ε * fixedMass ε - 1)) * ∫⁻ z, ENNReal.ofReal (1 + configDiam z / t) ∂μ.variation)
    (hzero : (t ^ p • μ.map (fun z i => t • z i)) univ = 0) :
    (displaceAll (spreadLaw ε t 1) (t ^ p • μ.map (fun z i => t • z i))).variation univ ≤
      ENNReal.ofReal (C * M * t ^ (p - (4 * alphaExp ε * fixedMass ε - 1))) := by
  have hh := hmem _ hzero
  rw [dilated_first_moment ht] at hh
  refine hh.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hm)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul (by positivity)]
  have hpow : (1 / t) ^ (4 * alphaExp ε * fixedMass ε - 1) * t ^ p = t ^ (p - (4 * alphaExp ε * fixedMass ε - 1)) := by
    rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow, one_div, mul_comm, ← div_eq_mul_inv]
    exact (Real.rpow_sub ht p (4 * alphaExp ε * fixedMass ε - 1)).symm
  congr 1
  rw [← hpow]
  ring

/-- The estimate `‖ℛ₁‖ ≤ Cε²` in Step 1, line 4480. -/
public theorem vertexDefect_variation_bound (h1 : Phi44Eps.CloseTwoPoints.Stmt) (h2 : Phi44Eps.SpreadLossOfMemory.Stmt) (h3 : Phi44Eps.CutoffCovarianceFlow.Stmt) (h4 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h5 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (h6 : Phi44Eps.SpreadLawTransform.Stmt) (h7 : Phi44Eps.FixedShapeLeading.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h11 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → (vertexDefect ε 1).variation univ ≤ ENNReal.ofReal (C * ε ^ 2) := by
  obtain ⟨Cs, es, hes, HS⟩ := vertexForcingBound_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨Cm, em, hem, HM⟩ := h2
  obtain ⟨_, e4, he4, H4⟩ := h4
  obtain ⟨e6, he6, H6⟩ := h6
  obtain ⟨e8, he8, H8⟩ := h8
  obtain ⟨C9, e9, he9, H9⟩ := h9
  obtain ⟨C10, e10, he10, H10⟩ := h10
  obtain ⟨e11, he11, H11⟩ := h11
  let k := 2 * Real.pi ^ 2 / 9
  let M := |Cm| + 1
  let W := 2 * (|Cs| + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨4 * M * W, min (min es em) (min (min e4 e6) (min (min e8 e9) (min (min e10 e11) (min (1 / 5) (min (k / (|C9| + 1)) (1 / (2 * (1 + 8 * |C9|)))))))), by positivity, ?_⟩
  intro ε he hel
  simp only [lt_min_iff] at hel
  obtain ⟨⟨hs, hm⟩, ⟨hh4, hh6⟩, ⟨hh8, hh9⟩, ⟨hh10, hh11⟩, he1, hgsmall, hbsmall⟩ := hel
  have he' : ε < 1 := by linarith
  obtain ⟨hy, hy', hg, hprob, hshape, hmass⟩ := H9 ε he hh9
  change |fixedCoupling ε - k * ε| ≤ C9 * ε ^ 2 at hg
  have hg0 : 0 ≤ fixedCoupling ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < |C9| + 1)).mp hgsmall
    nlinarith only [(abs_le.mp hg).1, mul_le_mul_of_nonneg_right (le_abs_self C9) (sq_nonneg ε), mul_lt_mul_of_pos_right h he, sq_nonneg ε]
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (zero_le_one.trans hy) (FreeField.cutMass_pos he' one_pos).le
  have hV2 : IsFiniteMeasure (fixedCutShape ε 2 1) := ⟨by rw [(hmass 1 one_pos).2]; exact ENNReal.ofReal_lt_top⟩
  have hV3 : IsFiniteMeasure (fixedCutShape ε 3 1) := by
    have := hshape 3 (by norm_num)
    exact ⟨by rw [fixedCutShape, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hPfin : IsFiniteMeasure (fixedCutCov ε 1) := ⟨by rw [(hmass 1 one_pos).1]; exact ENNReal.ofReal_lt_top⟩
  let p := 4 * alphaExp ε - ε
  let a := alphaExp ε * fixedMass ε
  let b := p - (4 * a - 1)
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have ha : 0 ≤ a := mul_nonneg hα (zero_le_one.trans hy)
  have hp : 1 ≤ p := by dsimp [p, alphaExp]; linarith
  have hb : 1 / 2 ≤ b := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + 8 * |C9|))).mp hbsmall
    have h' : fixedMass ε - 1 ≤ |C9| * ε := by linarith [mul_le_mul_of_nonneg_right (le_abs_self C9) he.le]
    have h'' := mul_le_mul hα2 h' (show 0 ≤ fixedMass ε - 1 by linarith) (by norm_num : 0 ≤ (2 : ℝ))
    dsimp [b, p, a]
    nlinarith only [h, h'']
  obtain ⟨hflow, hSweight⟩ := HS ε he hs
  have hSscale (t : ℝ) (ht : 0 < t) := vertexForcing_scale ε ht he.le he' hχ hg0
  have hRscale (t : ℝ) (ht : 0 < t) := vertexDefect_scale ε ht hχ hg0
  have hSY (t : ℝ) (ht : 0 < t) := H11 ε he hh11 t ht
  have hP_even (t : ℝ) (ht : 0 < t) := (hSY t ht).1
  have hR_even := vertexDefect_even (hP_even 1 one_pos) ((hSY 1 one_pos).2 2 (by norm_num)).1
  have hR_pin := vertexDefect_pinned ((hSY 1 one_pos).2 2 (by norm_num)).2.1
  have hRzero (t : ℝ) (ht : 0 < t) : vertexDefect ε t univ = 0 := (H4 ε he hh4 t ht).2.2.2.2.2.2.2
  have hSp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := (H6 ε he hh6 t 1 ht.1 ht.2)
  have hNfin (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : IsFiniteMeasure (spreadLaw ε t 1) := ⟨by rw [(hSp t ht).1]; exact ENNReal.ofReal_lt_top⟩
  have hNeven (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : IsEvenMeasure (spreadLaw ε t 1) := by
    have := hNfin t ht
    exact spreadLaw_even ε t 1 ht.1 ht.2 hP_even
  have hmem (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (μ : SignedMeasure (Fin 4 → Space)) (hz : μ univ = 0) :
      (displaceAll (spreadLaw ε t 1) μ).variation univ ≤ ENNReal.ofReal (M * (1 / t) ^ (4 * alphaExp ε * fixedMass ε - 1)) * ∫⁻ z, ENNReal.ofReal (1 + configDiam z / t) ∂μ.variation := by
    have hh := HM ε he hm t 1 ht.1 ht.2 μ hz
    refine hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_abs_self Cm]) (Real.rpow_nonneg (div_nonneg zero_le_one ht.1.le) _)
  have hSt : ∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂(vertexForcing ε 1).variation ≤ ENNReal.ofReal (W * ε ^ 2) := by
    have h := lintegral_mono (μ := (vertexForcing ε 1).variation) (f := fun z => ENNReal.ofReal (1 + configDiam z))
      (g := fun z => 2 * vertexWeight z) (fun z => (first_weight_le z).trans (mul_le_mul' le_rfl le_self_add))
    rw [lintegral_const_mul _ vertexWeight_measurable] at h
    refine h.trans ((mul_le_mul' le_rfl hSweight).trans ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by dsimp [W]; nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Cs) (sq_nonneg ε)])
  have hRf := defect_first_moment_finite (H10 ε he hh10).1 (by simpa only [Nat.reduceSub, pow_one] using (H10 ε he hh10).2 2 (Or.inl rfl))
  let L := (∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂(vertexDefect ε 1).variation).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLbound : ∫⁻ z, ENNReal.ofReal (1 + configDiam z) ∂(vertexDefect ε 1).variation ≤ ENNReal.ofReal L := (ENNReal.ofReal_toReal hRf).symm.le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let B : ℝ → ℝ := fun t => M * (W * ε ^ 2) * t ^ (b - 1)
  have hmemS (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ((t⁻¹ : ℝ) • displaceAll (spreadLaw ε t 1) (vertexForcing ε t)).variation univ ≤ ENNReal.ofReal (B t) := by
    have hz : (t ^ p • (vertexForcing ε 1).map (fun z i => t • z i)) univ = 0 := by rw [← hSscale t ht.1]; exact (hflow t ht.1).1
    have h := memory_scaled ht.1 ht.2 hM (show 0 ≤ W * ε ^ 2 by positivity) hSt (hmem t ht) hz
    rw [← hSscale t ht.1] at h
    rw [VectorMeasure.variation_smul, ← Measure.coe_nnreal_smul, ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul' le_rfl h).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
    dsimp [B, b, a]
    rw [Real.rpow_sub_one ht.1.ne']
    ring_nf
  have hBint : IntegrableOn B (Ioc 0 1) := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := b - 1) (by linarith)).1.const_mul _
  have hB0 (t : ℝ) (ht : 0 < t) : 0 ≤ B t := by dsimp [B]; positivity
  have hBtotal : ∫ t in Ioc 0 (1 : ℝ), B t ≤ 2 * (M * (W * ε ^ 2)) := by
    dsimp [B]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith : -1 < b - 1)), sub_add_cancel, Real.one_rpow, Real.zero_rpow (by linarith : b ≠ 0), sub_zero]
    have h : 1 / b ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    calc M * (W * ε ^ 2) * (1 / b) ≤ M * (W * ε ^ 2) * 2 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hNmeas := spreadLaw_measurable ε 1 hNfin
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (vertexDefect ε 1).variation univ ≤ ENNReal.ofReal (M * L * t ^ b) + ENNReal.ofReal (4 * M * W * ε ^ 2) := by
    have hz : (t ^ p • (vertexDefect ε 1).map (fun z i => t • z i)) univ = 0 := by rw [← hRscale t ht.1]; exact hRzero t ht.1
    have hi := memory_scaled ht.1 ht.2 hM hL hLbound (hmem t ht) hz
    rw [← hRscale t ht.1] at hi
    have hF (q : Fin 4 → Space) (hq : ∑ i, q i = 0) := vertex_duhamel_fourier ht.1 ht.2 q hq
      (fun i z hz => ((H8 ε he hh8 z hz).1 (q i)).continuousAt.continuousWithinAt) hSscale
      (fun z hz => (hflow z hz).2 q hq) (fun z hz => (hSp z hz).2) hNfin hNeven
    have hBsub : IntegrableOn B (Ioo t 1) := hBint.mono_set (fun z hz => ⟨ht.1.trans hz.1, hz.2.le⟩)
    have hh := duhamel_variation ht.1 ht.2 ha hp (fun s => spreadLaw ε s 1) (vertexDefect ε) (vertexForcing ε)
      (fun s hs => (hSp s hs).1) hNmeas hSscale hR_even hR_pin hF B hBsub
      (fun z hz => hB0 z (ht.1.trans hz.1)) (fun z hz => hmemS z ⟨ht.1.trans hz.1, hz.2⟩)
    have hBi : ∫ z in Ioo t 1, B z ≤ ∫ z in Ioc 0 (1 : ℝ), B z :=
      setIntegral_mono_set hBint ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun z hz => hB0 z hz.1)) (.of_forall fun z hz => ⟨ht.1.trans hz.1, hz.2.le⟩)
    rw [show p - (4 * alphaExp ε * fixedMass ε - 1) = b by dsimp [b, a]; ring] at hi
    refine hh.trans (add_le_add hi (ENNReal.ofReal_le_ofReal ?_))
    linarith only [hBi, hBtotal]
  let C := 4 * M * W * ε ^ 2
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (M * L * t ^ b) + ENNReal.ofReal C) (𝓝[>] 0) (𝓝 (ENNReal.ofReal C)) := by
    have hrp := (Real.continuousAt_rpow_const 0 b (Or.inr (by linarith))).tendsto.const_mul (M * L)
    rw [Real.zero_rpow (by linarith : b ≠ 0), mul_zero] at hrp
    have hh := (ENNReal.continuous_ofReal.tendsto 0).comp hrp
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_add] using (hh.add_const (ENNReal.ofReal C)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht using hbound t ht)

end Phi44Eps.Proofs.Bounds
