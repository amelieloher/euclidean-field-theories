module

public import Phi44.Defs.P1.Continuum
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Fourier coordinates for the Sobolev norm in paper line 3368, ported from
`Phi44/Proofs/P1/GFF/Fourier.lean` into the W2 namespace. -/

public noncomputable section

open MeasureTheory FourierTransform Topology Filter WithLp
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff Distributions ComplexConjugate

namespace Phi44.Proofs.W2.CountableCost

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev Frequency := Lp ℂ 2 (volume : Measure E4)

private def angularScale : ℝ := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale := by
  unfold angularScale
  positivity

private theorem norm_eq_euclidNorm (x : E4) : ‖x‖ = euclidNorm (ofLp x) := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm, Real.norm_eq_abs, sq_abs]

private theorem inner_eq_dot (x p : E4) : ⟪x, p⟫ = ∑ i : Fin 4, p i * x i := by
  simp [PiLp.inner_apply, mul_comm]

private def testSchwartz {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) : 𝓢(E4, ℂ) :=
  ((u.hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ))).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (u.contDiff.comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 4 => ℝ)).contDiff))

private theorem testSchwartz_apply {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (x : E4) :
    testSchwartz u x = (u (ofLp x) : ℂ) := rfl

private theorem fourier_testSchwartz {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (ξ : E4) :
    (𝓕 (testSchwartz u)) ξ = fourierR4 u (ofLp (angularScale • ξ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourierR4]
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [testSchwartz_apply]
  simp only [fourierIntegrand, smul_eq_mul, ← inner_eq_dot, inner_smul_right]
  unfold angularScale
  push_cast
  ring_nf

private theorem lintegral_angular (f : (Fin 4 → ℝ) → ℝ≥0∞) :
    (∫⁻ ξ : E4, f (ofLp (angularScale • ξ))) =
      ENNReal.ofReal (angularScale⁻¹ ^ 4) * ∫⁻ p, f p := by
  let e : E4 ≃ᵐ E4 :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr angularScale_pos.ne').unit).toMeasurableEquiv
  change (∫⁻ ξ, f (ofLp (e ξ))) = _
  rw [← lintegral_map_equiv (fun ξ => f (ofLp ξ)) e]
  change (∫⁻ ξ, f (ofLp ξ) ∂Measure.map (fun x : E4 => angularScale • x) volume) = _
  rw [Measure.map_addHaar_smul volume angularScale_pos.ne', finrank_euclideanSpace_fin,
    lintegral_smul_measure, abs_of_nonneg (by positivity), ← inv_pow, smul_eq_mul]
  exact congrArg (ENNReal.ofReal (angularScale⁻¹ ^ 4) * ·)
    ((PiLp.volume_preserving_ofLp (Fin 4)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding f)

private def weight (s : ℝ) (ξ : E4) : ℝ :=
  (1 + ‖angularScale • ξ‖ ^ 2) ^ (s / 2)

private theorem weight_nonneg (s : ℝ) (ξ : E4) : 0 ≤ weight s ξ := by
  unfold weight
  positivity

private theorem weight_sq (s : ℝ) (ξ : E4) :
    weight s ξ ^ 2 = (1 + ‖angularScale • ξ‖ ^ 2) ^ s := by
  rw [weight, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num

private theorem weight_growth (s : ℝ) : (weight s).HasTemperateGrowth :=
  (Function.hasTemperateGrowth_one_add_norm_sq_rpow E4 (s / 2)).comp
    (angularScale • ContinuousLinearMap.id ℝ E4).hasTemperateGrowth

private theorem complexWeight_growth (s : ℝ) :
    (fun ξ : E4 => (weight s ξ : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (weight_growth s)

private def weighted (s : ℝ) : 𝓢(E4, ℂ) →L[ℂ] 𝓢(E4, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : E4 => (weight s ξ : ℂ))

private theorem weighted_apply (s : ℝ) (f : 𝓢(E4, ℂ)) (ξ : E4) :
    weighted s f ξ = (weight s ξ : ℂ) * f ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (complexWeight_growth s) f ξ

private def testFrequency {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u : TestFn Q) : Frequency :=
  (weighted s (𝓕 (testSchwartz u))).toLp 2 volume

private theorem testFrequency_add {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u v : TestFn Q) :
    testFrequency s (u + v) = testFrequency s u + testFrequency s v := by
  have h : testSchwartz (u + v) = testSchwartz u + testSchwartz v := by
    ext x
    simp [testSchwartz_apply]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (weighted s (𝓕 (testSchwartz (u + v)))) = _
  rw [h]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume
    (weighted s (fourierCLM ℂ 𝓢(E4, ℂ) (testSchwartz u + testSchwartz v))) = _
  rw [map_add, map_add, map_add]
  rfl

private theorem testFrequency_smul {Q : Set (Fin 4 → ℝ)} (s c : ℝ) (u : TestFn Q) :
    testFrequency s (c • u) = c • testFrequency s u := by
  have h : testSchwartz (c • u) = (c : ℂ) • testSchwartz u := by
    ext x
    simp [testSchwartz_apply, smul_eq_mul]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (weighted s (𝓕 (testSchwartz (c • u)))) = _
  rw [h, fourier_smul, map_smul, map_smul]
  rfl

private theorem enorm_toLp_sq (f : 𝓢(E4, ℂ)) :
    ‖f.toLp 2 volume‖ₑ ^ 2 = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp f 2 volume)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num)
    f.continuous.aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) at h
  simpa only [ENNReal.rpow_natCast] using h

private theorem testFrequency_norm {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u : TestFn Q) :
    ‖testFrequency s u‖ₑ = sobolevNorm s u := by
  have key : ‖testFrequency s u‖ₑ ^ 2 =
      ENNReal.ofReal (angularScale⁻¹ ^ 4) *
        ∫⁻ p, ENNReal.ofReal ((1 + euclidNorm p ^ 2) ^ s) * ‖fourierR4 u p‖ₑ ^ 2 := by
    unfold testFrequency
    rw [enorm_toLp_sq, ← lintegral_angular]
    congr 1
    ext ξ
    rw [weighted_apply, fourier_testSchwartz, enorm_mul, mul_pow, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), ← ENNReal.ofReal_pow
        (weight_nonneg _ _), weight_sq, norm_eq_euclidNorm]
  rw [sobolevNorm, ← show angularScale = 2 * Real.pi from rfl, ← key, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num


variable {Q : Set (Fin 4 → ℝ)} {s : ℝ}

private theorem frequency_sub (u v : TestFn Q) :
    testFrequency s (u - v) = testFrequency s u - testFrequency s v := by
  rw [sub_eq_add_neg, testFrequency_add, ← neg_one_smul ℝ v, testFrequency_smul,
    neg_one_smul, sub_eq_add_neg]

private theorem evaluation_tendsto (U : SobolevDual s Q) {u : TestFn Q} {v : ℕ → TestFn Q}
    (hv : Tendsto (fun n => testFrequency s (v n)) atTop (𝓝 (testFrequency s u))) :
    Tendsto (fun n => U.1 (v n)) atTop (𝓝 (U.1 u)) := by
  obtain ⟨C, hC⟩ := U.2.2
  let L : TestFn Q →ₗ[ℝ] ℝ := U.2.1.mk' U.1
  have h (n : ℕ) : ‖U.1 (v n) - U.1 u‖ ≤ (C : ℝ) * ‖testFrequency s (v n) - testFrequency s u‖ := by
    have hb := hC (v n - u)
    rw [← testFrequency_norm, frequency_sub] at hb
    change ENNReal.ofReal |L (v n - u)| ≤ _ at hb
    rw [map_sub] at hb
    change ENNReal.ofReal ‖U.1 (v n) - U.1 u‖ ≤ _ at hb
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) h (by simpa only [mul_zero] using hv.const_mul (C : ℝ))

private theorem exists_countable_frequency_indices (s : ℝ) (Q : Set (Fin 4 → ℝ)) :
    ∃ S : Set (TestFn Q), S.Countable ∧
      ∀ u : TestFn Q, ∃ v : ℕ → S,
        Tendsto (fun n => testFrequency s (v n : TestFn Q)) atTop (𝓝 (testFrequency s u)) := by
  classical
  have : IsSeparable (volume : Measure E4) := isSeparable_of_sigmaFinite _
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology Frequency := inferInstanceAs
    (SecondCountableTopology (Lp ℂ 2 (volume : Measure E4)))
  let J := testFrequency (Q := Q) s
  obtain ⟨D, hDc, hDr, hD⟩ := TopologicalSpace.exists_countable_dense_subset (Set.range J)
  let lift (y : D) : TestFn Q := Classical.choose (hDr y.2)
  have hlift (y : D) : J (lift y) = y := Classical.choose_spec (hDr y.2)
  refine ⟨Set.range lift, ?_, ?_⟩
  · have : Countable D := hDc.to_subtype
    exact Set.countable_range lift
  intro u
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp (hD ⟨u, rfl⟩)
  refine ⟨fun n => ⟨lift ⟨y n, hy n⟩, ⟨⟨y n, hy n⟩, rfl⟩⟩, ?_⟩
  change Tendsto (fun n => J (lift ⟨y n, hy n⟩)) atTop (𝓝 (J u))
  simpa only [hlift] using hlim

private theorem ratio_tendsto (U V : SobolevDual s Q) {u : TestFn Q} {v : ℕ → TestFn Q}
    (hv : Tendsto (fun n => testFrequency s (v n)) atTop (𝓝 (testFrequency s u)))
    (hu : testFrequency s u ≠ 0) :
    Tendsto (fun n => ENNReal.ofReal ((U.1 (v n) - V.1 (v n)) ^ 2) / sobolevNorm s (v n) ^ 2)
      atTop (𝓝 (ENNReal.ofReal ((U.1 u - V.1 u) ^ 2) / sobolevNorm s u ^ 2)) := by
  have hval := ((evaluation_tendsto U hv).sub (evaluation_tendsto V hv)).pow 2
  have hnum := (ENNReal.continuous_ofReal.tendsto _).comp hval
  have hnorm := ((ENNReal.continuous_pow 2).tendsto _).comp hv.enorm
  have hp : ‖testFrequency s u‖ₑ ^ (2 : ℕ) ≠ 0 := by
    simp [pow_two, enorm_ne_zero.2 hu]
  simp only [← testFrequency_norm]
  exact ENNReal.Tendsto.div hnum (Or.inr hp) hnorm (Or.inr ENNReal.ofReal_ne_top)

/-- The supremum that defines the dual cost is determined by one
countable family of test functions, common to all pairs of dual elements. -/
theorem exists_countable_cost_tests (s : ℝ) (Q : Set (Fin 4 → ℝ)) :
    ∃ S : Set (TestFn Q), S.Countable ∧ ∀ U V : SobolevDual s Q,
      sobolevDualDistSq U V =
        ⨆ u : S, ENNReal.ofReal ((U.1 u - V.1 u) ^ 2) / sobolevNorm s u ^ 2 := by
  obtain ⟨S, hS, hd⟩ := exists_countable_frequency_indices s Q
  refine ⟨S, hS, fun U V => le_antisymm ?_ ?_⟩
  · refine iSup_le fun u => ?_
    by_cases hz : testFrequency s u = 0
    · have hnorm : sobolevNorm s u = 0 := by rw [← testFrequency_norm, hz, enorm_zero]
      have hz_eval (W : SobolevDual s Q) : W.1 u = 0 := by
        obtain ⟨C, hC⟩ := W.2.2
        have hu := hC u
        rw [hnorm, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hu
        exact hu
      simp only [hz_eval, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,
        ENNReal.zero_div, zero_le]
    · obtain ⟨v, hv⟩ := hd u
      exact le_of_tendsto' (ratio_tendsto U V hv hz) (fun n => le_iSup (fun x : S =>
        ENNReal.ofReal ((U.1 x - V.1 x) ^ 2) / sobolevNorm s x ^ 2) (v n))
  · exact iSup_le fun u => le_iSup (fun x : TestFn Q =>
      ENNReal.ofReal ((U.1 x - V.1 x) ^ 2) / sobolevNorm s x ^ 2) u.1

/-- Measurability of the quadratic cost for the evaluation σ-algebra. -/
theorem measurable_sobolevDualDistSq :
    Measurable (fun z : SobolevDual s Q × SobolevDual s Q => sobolevDualDistSq z.1 z.2) := by
  obtain ⟨S, hS, h⟩ := exists_countable_cost_tests s Q
  have : Countable S := hS.to_subtype
  simp_rw [h]
  refine Measurable.iSup fun u => ?_
  have hu : Measurable (fun V : SobolevDual s Q => V.1 (u : TestFn Q)) :=
    (measurable_pi_apply u.1).comp measurable_evalDual
  exact (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).ennreal_ofReal.div_const _

end Phi44.Proofs.W2.CountableCost
