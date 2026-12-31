module

public import Phi44Eps.Proofs.S1112.Close.Regularizer
import Phi44Eps.Proofs.S1112.CutoffData.Cosines
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Testing the scale derivative with the inverse-square regularization

The scaling inequality of paper line 4399 gives a lower bound for the
radial derivative when the flow is tested against the regularization.
The Fourier representation makes the test legitimate for the equations
stated on cosine transforms.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Finset
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.ClosePoints

/-- The derivative of the cosine transform under dilation at scale one. -/
def radialCos (μ : Measure Space) (q : Space) : ℝ :=
  ∫ x, -Real.sin ⟪q, x⟫ * ⟪q, x⟫ ∂μ

theorem measurable_cosine (μ : Measure Space) [SFinite μ] : Measurable (measureFourier μ) :=
  (show StronglyMeasurable fun p : Space × Space => Real.cos ⟪p.1, p.2⟫ from
    (show Continuous fun p : Space × Space => Real.cos ⟪p.1, p.2⟫ by fun_prop).stronglyMeasurable).integral_prod_right'.measurable

theorem abs_cosine_le (μ : Measure Space) [IsFiniteMeasure μ] (q : Space) :
    |measureFourier μ q| ≤ μ.real univ := by
  simpa [measureFourier, one_mul] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun x => Real.cos ⟪q, x⟫) (.of_forall fun x => Real.abs_cos_le_one _)

theorem integrable_cosine (μ ν : Measure Space) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (measureFourier μ) ν :=
  Integrable.of_bound (measurable_cosine μ).aestronglyMeasurable _ (.of_forall (abs_cosine_le μ))

/-- Differentiating the mass factor and the scaled cosine. -/
theorem scaled_cosine_deriv (μ : Measure Space) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : Space => ‖x‖) μ) (β : ℝ) (q : Space) :
    HasDerivAt (fun r : ℝ => r ^ β * ∫ x, Real.cos (r * ⟪q, x⟫) ∂μ)
      (β * measureFourier μ q + radialCos μ q) 1 := by
  have h := (Real.hasDerivAt_rpow_const (p := β) (Or.inl one_ne_zero)).mul
    (CutoffData.hasDerivAt_integral_cos hμ (innerSL ℝ q) 1)
  convert h using 1 <;> simp [measureFourier, radialCos, mul_comm, Pi.mul_def]

/-- At every spatial point, the radial derivative of the regularization
is bounded below by minus twice the regularization. -/
private theorem regularizer_radial_lower {L : ℝ} (hL : 0 ≤ L) (x : Space) :
    -(2 * regularizer L x) ≤ ∫ q, -Real.sin ⟪q, x⟫ * ⟪q, x⟫ ∂frequencyLaw L := by
  let d := ∫ q, -Real.sin ⟪q, x⟫ * ⟪q, x⟫ ∂frequencyLaw L
  have h := CutoffData.hasDerivAt_integral_cos (frequencyLaw_norm_integrable (L := L)) (innerSL ℝ x) 1
  have h1 : HasDerivAt (fun r : ℝ => regularizer L (r • x)) d 1 := by
    have h' : HasDerivAt (fun r : ℝ => ∫ q, Real.cos (r * ⟪x, q⟫) ∂frequencyLaw L) d 1 := by
      simpa only [innerSL_apply_apply, one_mul, real_inner_comm x, d] using h
    refine h'.congr_of_eventuallyEq (.of_forall fun r => ?_)
    change regularizer L (r • x) = _
    rw [← regularizer_eq_fourier hL]
    simp only [inner_smul_right, real_inner_comm x]
  let G := fun r : ℝ => regularizer L (r • x) - r ^ (-2 : ℝ) * regularizer L x
  have hd : HasDerivAt G (d + 2 * regularizer L x) 1 := by
    have := h1.sub ((Real.hasDerivAt_rpow_const (p := -2) (Or.inl one_ne_zero)).mul_const (regularizer L x))
    convert this using 1
    simp [sub_eq_add_neg, neg_mul]
  have hG1 : G 1 = 0 := by simp [G]
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hge : 0 ≤ d + 2 * regularizer L x := by
    apply ge_of_tendsto ht
    have hp : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hp, self_mem_nhdsWithin] with r hr hlt
    have hr1 : r < 1 := hlt
    have hGr : G r ≤ 0 := by
      dsimp [G]
      rw [Real.rpow_neg hr.le, Real.rpow_two]
      exact sub_nonpos.mpr (regularizer_scale hL hr hr1.le x)
    rw [slope_fun_def_field, hG1]
    change 0 ≤ (G r - 0) / (r - 1)
    rw [sub_zero]
    exact div_nonneg_iff.mpr (Or.inr ⟨hGr, sub_nonpos.mpr hr1.le⟩)
  linarith only [hge]

/-- The regularized integral of the scale derivative is at least the
mass scaling exponent minus two times the integral of the weight. -/
theorem test_radial_lower {μ : Measure Space} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : Space => ‖x‖) μ) {L : ℝ} (hL : 0 ≤ L) (β : ℝ) :
    (β - 2) * (∫ x, regularizer L x ∂μ) ≤
      ∫ q, (β * measureFourier μ q + radialCos μ q) ∂frequencyLaw L := by
  have hprod : Integrable (fun p : Space × Space => -Real.sin ⟪p.1, p.2⟫ * ⟪p.1, p.2⟫)
      ((frequencyLaw L).prod μ) := by
    refine ((frequencyLaw_norm_integrable (L := L)).mul_prod hμ).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
    rw [norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (abs_real_inner_le_norm _ _)
  have hrad : Integrable (radialCos μ) (frequencyLaw L) := hprod.integral_prod_left
  have hswap : ∫ q, radialCos μ q ∂frequencyLaw L = ∫ x, ∫ q, -Real.sin ⟪q, x⟫ * ⟪q, x⟫ ∂frequencyLaw L ∂μ :=
    integral_integral_swap hprod
  have hc : ∫ q, measureFourier μ q ∂frequencyLaw L = ∫ x, regularizer L x ∂μ :=
    average_cosine (f := id) measurable_id hL
  rw [integral_add ((integrable_cosine μ _).const_mul _) hrad, integral_const_mul, hc, hswap]
  have hb : ∫ x, -(2 * regularizer L x) ∂μ ≤ ∫ x, ∫ q, -Real.sin ⟪q, x⟫ * ⟪q, x⟫ ∂frequencyLaw L ∂μ :=
    integral_mono ((integrable_regularizer measurable_id hL).const_mul 2).neg hprod.integral_prod_right (regularizer_radial_lower hL)
  rw [integral_neg, integral_const_mul] at hb
  change (β - 2) * (∫ x, regularizer L x ∂μ) ≤ _
  linarith only [hb]

/-! ### The two-point marginal and the scale of the fixed-point shape -/

/-- The measure of a difference of two of the points. -/
def pairMarginal {m : ℕ} (μ : Measure (Fin m → Space)) (i j : Fin m) : Measure Space :=
  μ.map fun z => z i - z j

instance instClosePairMarginalFinite {m : ℕ} (μ : Measure (Fin m → Space)) [IsFiniteMeasure μ]
    (i j : Fin m) : IsFiniteMeasure (pairMarginal μ i j) := Measure.isFiniteMeasure_map _ _

theorem pairMarginal_mass {m : ℕ} (μ : Measure (Fin m → Space)) (i j : Fin m) :
    (pairMarginal μ i j).real Set.univ = μ.real Set.univ := by
  rw [pairMarginal, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

/-- Frequencies of a test function of a difference of two points. -/
def pairFreq {m : ℕ} (i j : Fin m) (q : Space) : Fin m → Space := Pi.single i q - Pi.single j q

theorem pairFreq_sum {m : ℕ} (i j : Fin m) (q : Space) : ∑ k, pairFreq i j q k = 0 := by
  simp [pairFreq, Finset.sum_sub_distrib]

theorem inner_pairFreq {m : ℕ} (i j : Fin m) (q : Space) (z : Fin m → Space) :
    ∑ k, ⟪pairFreq i j q k, z k⟫ = ⟪q, z i - z j⟫ := by
  have h (a : Fin m) : (∑ k, ⟪(Pi.single a q : Fin m → Space) k, z k⟫) = ⟪q, z a⟫ := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [Pi.single_eq_of_ne hka]
    · simp
  simp only [pairFreq, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, h, inner_sub_right]

theorem configFourier_pair {m : ℕ} (μ : Measure (Fin m → Space)) (i j : Fin m) (q : Space) :
    configFourier μ (pairFreq i j q) = measureFourier (pairMarginal μ i j) q := by
  rw [configFourier, measureFourier, pairMarginal,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [inner_pairFreq]

theorem pairFreq_four (q : Space) : pairFreq (0 : Fin 4) 1 q = ![q, -q, 0, 0] := by
  ext k
  fin_cases k <;> simp [pairFreq]

theorem pairFreq_six (q : Space) : pairFreq (0 : Fin 6) 1 q = ![q, -q, 0, 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [pairFreq]

theorem fixedCutCov_finite (ε r : ℝ) : IsFiniteMeasure (fixedCutCov ε r) := by
  let : IsFiniteMeasure (fixedProfile ε) := by unfold fixedProfile; infer_instance
  constructor
  rw [fixedCutCov, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem fixedCutShape_finite (ε : ℝ) (n : ℕ) (r : ℝ) : IsFiniteMeasure (fixedCutShape ε n r) := by
  let : IsFiniteMeasure (fixedShape ε n) := by unfold fixedShape; infer_instance
  constructor
  rw [fixedCutShape, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem pairMarginal_firstMoment {m : ℕ} (μ : Measure (Fin m → Space)) (i j : Fin m) {M : ℝ}
    (hm : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    Integrable (fun x : Space => ‖x‖) (pairMarginal μ i j) := by
  rw [pairMarginal, integrable_map_measure continuous_norm.aestronglyMeasurable (by fun_prop : Measurable (fun z : Fin m → Space => z i - z j)).aemeasurable]
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono fun z => ?_).trans_lt (hm.trans_lt ENNReal.ofReal_lt_top)
  have hd : ‖z i - z j‖ ≤ configDiam z := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded (mem_range_self i) (mem_range_self j)
  rw [← ofReal_norm]
  change ENNReal.ofReal ‖‖z i - z j‖‖ ≤ _
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [hd, sq_nonneg (configDiam z - 1 / 2)])

/-- The exponent in e.ampl.data (paper line 4265). -/
def shapePower (ε : ℝ) (n : ℕ) : ℝ := n * alphaExp ε + 3 * ((n : ℝ) - 1)

theorem fixedCutShape_scale (ε : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    fixedCutShape ε n r = ENNReal.ofReal (r ^ shapePower ε n) •
      (fixedCutShape ε n 1).map (fun z i => r • z i) := by
  simp only [fixedCutShape, shapePower, Real.one_rpow, mul_one, one_smul, Measure.map_id']
  rw [Measure.map_smul _ (by fun_prop : Measurable (fun z : Fin (2 * n) → Space => fun i => r • z i)).aemeasurable,
    smul_smul]
  congr 1
  rw [mul_comm (ENNReal.ofReal (r ^ _)), ← ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _)]

theorem fixedCutShape_pair_deriv (ε : ℝ) (n : ℕ) (i j : Fin (2 * n)) (q : Space)
    (hμ : Integrable (fun x : Space => ‖x‖) (pairMarginal (fixedCutShape ε n 1) i j)) :
    HasDerivAt (fun r => configFourier (fixedCutShape ε n r) (pairFreq i j q))
      (shapePower ε n * measureFourier (pairMarginal (fixedCutShape ε n 1) i j) q +
        radialCos (pairMarginal (fixedCutShape ε n 1) i j) q) 1 := by
  let : IsFiniteMeasure (fixedCutShape ε n 1) := fixedCutShape_finite ε n 1
  refine (scaled_cosine_deriv _ hμ _ _).congr_of_eventuallyEq ((eventually_gt_nhds one_pos).mono fun r hr => ?_)
  change configFourier (fixedCutShape ε n r) (pairFreq i j q) =
    r ^ shapePower ε n * ∫ x, Real.cos (r * ⟪q, x⟫) ∂pairMarginal (fixedCutShape ε n 1) i j
  rw [fixedCutShape_scale ε n hr, configFourier, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul,
    integral_map (by fun_prop : Measurable (fun z : Fin (2 * n) → Space => fun i => r • z i)).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), pairMarginal,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [inner_smul_right, ← Finset.mul_sum, inner_pairFreq]

end Phi44Eps.Proofs.ClosePoints
