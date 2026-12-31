module

public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum covariance and the rescaled field on cubes

The Fourier convention is that of Corollary 1.2, line 3368. The test functions
are transported to Euclidean space to apply the Schwartz-space Plancherel theorem.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs

private abbrev X := Fin 4 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 4)

private def coords : E ≃ᵐ X :=
  (MeasurableEquiv.toLp 2 X).symm

private theorem coords_preserving : MeasurePreserving coords volume volume :=
  PiLp.volume_preserving_ofLp (Fin 4)

private theorem norm_fourierIntegrand (u : X → ℝ) (q x : X) :
    ‖fourierIntegrand u q x‖ = ‖u x‖ := by
  simp [fourierIntegrand, Complex.norm_exp, Complex.mul_re]

private theorem integrable_fourierIntegrand {Q : Set X} (u : TestFn Q) (q : X) :
    Integrable (fourierIntegrand u q) := by
  apply (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).norm.mono'
  · apply Continuous.aestronglyMeasurable
    unfold fourierIntegrand
    have hu : Continuous (u : X → ℝ) := u.continuous
    fun_prop
  · exact Filter.Eventually.of_forall fun x => (norm_fourierIntegrand u q x).le

private def complexTest {Q : Set X} (u : TestFn Q) : 𝓢(E, ℂ) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hc : HasCompactSupport (Complex.ofReal ∘ u ∘ e) := by
    exact (u.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal ∘ u ∘ e) :=
    Complex.ofRealCLM.contDiff.comp (u.contDiff.comp e.contDiff)
  exact hc.toSchwartzMap hd

private theorem complexTest_apply {Q : Set X} (u : TestFn Q) (x : E) :
    complexTest u x = (u (coords x) : ℂ) := rfl

private theorem fourier_scaled {Q : Set X} (u : TestFn Q) (q : E) :
    fourierR4 u ((2 * Real.pi) • coords q) = 𝓕 (complexTest u) q := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourierR4,
    ← coords_preserving.integral_comp' (f := coords)]
  apply integral_congr_ae
  filter_upwards with x
  rw [fourierIntegrand, complexTest_apply, smul_eq_mul]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Pi.smul_apply, smul_eq_mul]
  change -(Complex.I * (↑(∑ k, (2 * Real.pi * q k) * x k) : ℂ)) =
    ↑(-2 * Real.pi * ∑ k, q k * x k) * Complex.I
  simp_rw [mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

private theorem fourier_unscaled {Q : Set X} (u : TestFn Q) (q : X) :
    fourierR4 u q = 𝓕 (complexTest u) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 q) := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  convert (fourier_scaled u ((2 * Real.pi)⁻¹ • WithLp.toLp 2 q)) using 2
  change q = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • q)
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem continuous_fourierR4 {Q : Set X} (u : TestFn Q) :
    Continuous (fourierR4 u) := by
  rw [funext (fourier_unscaled u)]
  exact (𝓕 (complexTest u)).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).const_smul ((2 * Real.pi)⁻¹))

private theorem integrable_fourier_sq {Q : Set X} (u : TestFn Q) :
    Integrable (fun q => ‖fourierR4 u q‖ ^ 2) := by
  have h : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  have hg := ((𝓕 (complexTest u)).memLp 2 volume).integrable_norm_pow (p := 2) (by decide)
  have hp := PiLp.volume_preserving_toLp (Fin 4)
  simpa only [Function.comp_def, fourier_unscaled u] using
    hp.integrable_comp_of_integrable (hg.comp_smul h)

private theorem lintegral_enorm_sq_eq {Y F : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup F] {f : Y → F} {μ : Measure Y}
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem plancherel {Q : Set X} (u : TestFn Q) :
    (∫⁻ x, ‖u x‖ₑ ^ 2) = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) *
      ∫⁻ q, ‖fourierR4 u q‖ₑ ^ 2 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hu : Integrable (fun x => ‖u x‖ ^ 2) :=
    (u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport (p := 2)).integrable_norm_pow
      (p := 2) (by decide)
  have h : (∫ x, ‖u x‖ ^ 2) = (2 * Real.pi)⁻¹ ^ 4 * ∫ q, ‖fourierR4 u q‖ ^ 2 := calc
    (∫ x, ‖u x‖ ^ 2) = ∫ y, ‖complexTest u y‖ ^ 2 := by
      rw [← coords_preserving.integral_comp' (f := coords)]
      simp only [complexTest_apply, Complex.norm_real]
    _ = ∫ q, ‖𝓕 (complexTest u) q‖ ^ 2 :=
      (SchwartzMap.integral_norm_sq_fourier (complexTest u)).symm
    _ = ∫ q : X, ‖fourierR4 u ((2 * Real.pi) • q)‖ ^ 2 := by
      rw [← coords_preserving.integral_comp' (f := coords)]
      simp only [fourier_scaled]
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun q : X => ‖fourierR4 u q‖ ^ 2) _ (hR := hπ.le)]
      rw [← inv_pow, smul_eq_mul]
      simp only [Module.finrank_pi, Fintype.card_fin]
  rw [lintegral_enorm_sq_eq hu, lintegral_enorm_sq_eq (integrable_fourier_sq u), h,
    ENNReal.ofReal_mul (by positivity)]

private theorem eLpNorm_two_le_sobolev {Q : Set X} (u : TestFn Q) {s : ℝ} (hs : 0 ≤ s) :
    eLpNorm (u : X → ℝ) 2 volume ≤ sobolevNorm s u := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    u.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [plancherel u, sobolevNorm]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  gcongr
  have hw : 1 ≤ (1 + euclidNorm q ^ 2) ^ s := Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) hs
  calc
    _ = 1 * ‖fourierR4 u q‖ₑ ^ 2 := (one_mul _).symm
    _ ≤ _ := by
      gcongr
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hw

private theorem norm_le_euclidNorm (q : X) : ‖q‖ ≤ euclidNorm q := by
  have he : euclidNorm q = ‖(WithLp.toLp 2 q : E)‖ := by
    rw [euclidNorm, ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 q),
      Real.sqrt_sq (norm_nonneg _)]
  rw [he, pi_norm_le_iff_of_nonempty]
  exact PiLp.norm_apply_le (WithLp.toLp 2 q)

private theorem norm_fourier_le {Q : Set X} (u : TestFn Q) (q : X) :
    ‖fourierR4 u q‖ ≤ ∫ x, ‖u x‖ := by
  unfold fourierR4
  simpa only [norm_fourierIntegrand] using norm_integral_le_integral_norm (fourierIntegrand u q)

private theorem integrable_variance {Q : Set X} (u : TestFn Q) {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun q => ‖fourierR4 u q‖ ^ 2 / (ν * euclidNorm q ^ 2)) := by
  let f := fun q => ‖fourierR4 u q‖ ^ 2 / (ν * euclidNorm q ^ 2)
  let B : Set X := Metric.ball 0 1
  have he : Continuous euclidNorm := by
    unfold euclidNorm
    fun_prop
  have hm : AEStronglyMeasurable f volume :=
    ((continuous_fourierR4 u).norm.pow 2).measurable.div
      ((he.pow 2).const_mul ν).measurable |>.aestronglyMeasurable
  have hp : ∀ᵐ q : X ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  have hB : IntegrableOn f B := by
    have hd : Module.finrank ℝ X = 4 := by simp
    apply integrableOn_ball_of_norm_le_rpow (μ := volume)
      (C := (∫ x, ‖u x‖) ^ 2 / ν) (α := 2) (by rw [hd]; decide) (by rw [hd]; norm_num) _ hm
    filter_upwards [ae_restrict_of_ae hp] with q hq
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hnum := pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le u q) 2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)),
      show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg q), Real.rpow_natCast]
    calc
      f q ≤ (∫ x, ‖u x‖) ^ 2 / (ν * ‖q‖ ^ 2) := by
        apply div_le_div₀ (sq_nonneg _) hnum (by positivity)
        gcongr
        exact norm_le_euclidNorm q
      _ = _ := by ring
  have hBc : IntegrableOn f Bᶜ := by
    apply Integrable.mono' ((integrable_fourier_sq u).div_const ν).restrict hm.restrict
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.compl :
      MeasurableSet Bᶜ)] with q hq
    have hq1 : 1 ≤ ‖q‖ := by
      simpa only [B, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hq
    have he1 := hq1.trans (norm_le_euclidNorm q)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    apply div_le_div_of_nonneg_left (sq_nonneg _) hν
    calc
      ν = ν * 1 := (mul_one _).symm
      _ ≤ ν * euclidNorm q ^ 2 := by gcongr; nlinarith
  exact integrableOn_univ.mp ((Set.union_compl_self B) ▸ integrableOn_union.mpr ⟨hB, hBc⟩)

public theorem continuumObjectsWellDefinedOnCubes : ContinuumObjectsWellDefinedOnCubes.Stmt := by
  intro ν hν a side O u
  refine ⟨integrable_fourierIntegrand u, ?_⟩
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have h := (integrable_variance u hν).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h
  refine (lintegral_congr_ae ?_).trans_lt h
  have hp : ∀ᵐ q : X ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hp] with q hq
  have hqpos := (norm_pos_iff.mpr hq).trans_le (norm_le_euclidNorm q)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_div_of_pos (by positivity : 0 < ν * euclidNorm q ^ 2),
    Real.enorm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]

private def cellIndex (R : ℝ) (x : X) : Site := fun k => ⌊R * x k⌋

private theorem measurable_cellIndex (R : ℝ) : Measurable (cellIndex R) :=
  Measurable.of_eval fun k => by
    change Measurable (fun x : X => ⌊R * x k⌋)
    have hk : Measurable (fun x : X => x k) := measurable_pi_apply k
    exact (hk.const_mul R).floor

private theorem isCompact_cube (a : X) (side : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    IsCompact (cube a side O) := by
  apply isCompact_Icc.image
  have hm : Continuous fun y : X => (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec y := by
    apply continuous_pi
    intro k
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (hm.const_smul side).const_add a

private theorem memLp_cubeField {Q : Set X} (hQ : IsCompact Q) (R : ℝ) (φ : Field) :
    MemLp (Q.indicator (rescaledField R φ)) 2 volume := by
  classical
  obtain ⟨M, hM, hbound⟩ := hQ.isBounded.exists_pos_norm_lt
  let D : Set Site := {y | ∀ k, y k ∈ Set.Icc ⌊-(|R| * M)⌋ ⌊|R| * M⌋}
  have hD : D.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  have hcell : ∀ x ∈ Q, cellIndex R x ∈ D := by
    intro x hx k
    have hk : |x k| ≤ M := (norm_le_pi_norm x k).trans (hbound x hx).le
    have hmul : |R * x k| ≤ |R| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    exact ⟨Int.floor_le_floor (abs_le.mp hmul).1, Int.floor_le_floor (abs_le.mp hmul).2⟩
  have hm : Measurable (Q.indicator (rescaledField R φ)) :=
    (Measurable.const_mul ((measurable_of_countable φ).comp (measurable_cellIndex R)) R).indicator
      hQ.measurableSet
  have hcs : HasCompactSupport (Q.indicator (rescaledField R φ)) := by
    apply hQ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hQ.isClosed
    exact Set.support_indicator_subset
  let C := ∑ y ∈ hD.toFinset, ‖R * φ y‖
  refine hcs.memLp_of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q
  · rw [Set.indicator_of_mem hx]
    change ‖R * φ (cellIndex R x)‖ ≤ C
    exact Finset.single_le_sum (fun y _ => norm_nonneg (R * φ y)) (hD.mem_toFinset.mpr (hcell x hx))
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact Finset.sum_nonneg fun y _ => norm_nonneg (R * φ y)

private theorem cubeField_mul_eq {Q : Set X} (R : ℝ) (φ : Field) (u : TestFn Q) :
    (fun x => Q.indicator (rescaledField R φ) x * u x) = fun x => rescaledField R φ x * u x := by
  funext x
  by_cases hx : x ∈ Q
  · rw [Set.indicator_of_mem hx]
  · have hu : u x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx (interior_subset (u.tsupport_subset h))
    rw [hu, mul_zero, mul_zero]

private theorem integrable_pairing {Q : Set X} (hQ : IsCompact Q) (R : ℝ) (φ : Field)
    (u : TestFn Q) : Integrable (fun x => rescaledField R φ x * u x) := by
  rw [← cubeField_mul_eq R φ u]
  exact (memLp_cubeField hQ R φ).integrable_mul
    (u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport (p := 2))

private theorem pairing_isDual {Q : Set X} (hQ : IsCompact Q) {s : ℝ} (hs : 0 ≤ s)
    (R : ℝ) (φ : Field) : IsSobolevDualElement s (rescaledPairing R Q φ) := by
  refine ⟨⟨?_, ?_⟩, (eLpNorm (Q.indicator (rescaledField R φ)) 2 volume).toNNReal, ?_⟩
  · intro u v
    unfold rescaledPairing
    simp_rw [add_apply, mul_add]
    exact integral_add (integrable_pairing hQ R φ u) (integrable_pairing hQ R φ v)
  · intro c u
    unfold rescaledPairing
    simp only [smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_left_comm (rescaledField R φ x) c (u x)
  · intro u
    let F := Q.indicator (rescaledField R φ)
    have hF : MemLp F 2 volume := memLp_cubeField hQ R φ
    have hu : MemLp (u : X → ℝ) 2 volume :=
      u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
    rw [ENNReal.coe_toNNReal hF.eLpNorm_ne_top, rescaledPairing, ← cubeField_mul_eq R φ u]
    calc
      ENNReal.ofReal |∫ x, F x * u x| ≤ eLpNorm (fun x => F x * u x) 1 volume := by
        have hm : AEStronglyMeasurable (fun x => F x * u x) volume :=
          (hF.integrable_mul hu).aestronglyMeasurable
        rw [← Real.norm_eq_abs, ofReal_norm, eLpNorm_one_eq_lintegral_enorm hm]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm F 2 volume * eLpNorm (u : X → ℝ) 2 volume := by
        simpa only [ENNReal.coe_one, one_mul] using
          (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
            (· * ·) 1 continuous_mul
            hF.aestronglyMeasurable hu.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [NNReal.coe_one, one_mul, norm_mul]))
      _ ≤ _ := by gcongr; exact eLpNorm_two_le_sobolev u hs

private theorem measurable_pairing {Q : Set X} (R : ℝ) (u : TestFn Q) :
    Measurable (fun φ => rescaledPairing R Q φ u) := by
  have he : Measurable (fun z : Field × Site => z.1 z.2) :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply y
  have hc : Measurable (fun z : Field × X => (z.1, cellIndex R z.2)) :=
    measurable_fst.prodMk ((measurable_cellIndex R).comp measurable_snd)
  have hm : Measurable (fun z : Field × X => rescaledField R z.1 z.2 * u z.2) :=
    ((he.comp hc).const_mul R).mul (u.continuous.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

public theorem rescaledFieldSobolevDual : RescaledFieldSobolevDual.Stmt := by
  intro s hs R _hR a side O
  let Q := cube a side O
  have hQ : IsCompact Q := isCompact_cube a side O
  have hdual := pairing_isDual hQ hs R
  refine ⟨integrable_pairing hQ R, hdual, ?_⟩
  change Measurable[inferInstance, MeasurableSpace.comap evalDual inferInstance]
    (rescaledDual s R Q)
  rw [measurable_comap_iff]
  apply Measurable.of_eval
  intro u
  convert measurable_pairing R u using 1
  funext φ
  change evalDual (rescaledDual s R Q φ) u = _
  have hφ : rescaledDual s R Q φ = (⟨rescaledPairing R Q φ, hdual φ⟩ : SobolevDual s Q) :=
    dite_eq_left (hdual φ)
  rw [hφ]
  rfl

end Phi44.Proofs
