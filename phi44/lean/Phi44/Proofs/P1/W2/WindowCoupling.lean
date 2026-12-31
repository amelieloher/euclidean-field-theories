module

public import Phi44.Proofs.P1.W2.PeriodicWindow
public import Phi44.Statements.P1.GaussianCouplingBound
import Phi44.Proofs.P1.W2.CellCoupling
import Phi44.Proofs.P1.W2.SpectralIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-! The expected localized Fourier cost of the lattice coupling, paper lines 3387–3393. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ
local notation "Triple" => Field × Field × Field

@[expose] def scale : ℝ := 2 * Real.pi
private theorem scale_pos : 0 < scale := by unfold scale; positivity

@[expose] def physical (x : X) : E := scale⁻¹ • toLp 2 x

private theorem physical_integral (F : E → ℂ) :
    (∫ x, F (physical x)) = scale ^ 4 • ∫ z, F z := by
  let e := MeasurableEquiv.toLp 2 X
  have he := (PiLp.volume_preserving_ofLp (Fin 4)).symm e.symm
  have hi := he.integral_comp e.measurableEmbedding (fun z : E => F (scale⁻¹ • z))
  change (∫ x, F (physical x)) = _ at hi
  rw [hi, Measure.integral_comp_inv_smul_of_nonneg _ _ scale_pos.le, finrank_euclideanSpace_fin]

private theorem continuous_physical : Continuous physical := by
  unfold physical
  exact ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.continuous).const_smul scale⁻¹

private theorem physical_coord (x : X) (i : Fin 4) : x i = scale * physical x i := by
  change x i = scale * (scale⁻¹ * x i)
  rw [← mul_assoc, mul_inv_cancel₀ scale_pos.ne', one_mul]

private theorem continuous_wave' (q : E) : Continuous (wave q) := by
  unfold wave
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (by fun_prop : Continuous (fun z : E => 2 * Real.pi * ⟪z, q⟫))).const_mul _)

@[expose] def testWeight (θ : E → ℂ) (R : ℝ) (q : E) (x : X) : ℂ :=
  (R : ℂ) * (θ (physical x) * wave (-q) (physical x))

/-- The angular Fourier transform of the windowed difference of the two rescaled fields. -/
@[expose] def localizedFourierError (θ : E → ℂ) (R : ℝ) (t : Triple) (q : E) : ℂ :=
  ∫ x : X, ((t.1 - t.2.1) (fun i => ⌊R * x i⌋) : ℂ) * testWeight θ R q x

private theorem testWeight_integrable {θ : E → ℂ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (R : ℝ) (q : E) :
    Integrable (testWeight θ R q) ∧ HasCompactSupport (testWeight θ R q) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.trans
    (Homeomorph.smulOfNeZero scale⁻¹ (inv_ne_zero scale_pos.ne'))
  have hcp : HasCompactSupport (fun x => θ (physical x)) := hc.comp_homeomorph e
  have hc' : HasCompactSupport (testWeight θ R q) :=
    hcp.mono (f' := testWeight θ R q) fun x hx hz => hx (by simp [testWeight, hz])
  have hθ' : Continuous (testWeight θ R q) :=
    ((hθ.comp continuous_physical).mul ((continuous_wave' _).comp continuous_physical)).const_mul _
  exact ⟨hθ'.integrable_of_hasCompactSupport hc', hc'⟩

private theorem measurable_site_readout :
    Measurable (fun z : Triple × Site => (z.1.1 - z.1.2.1) z.2) := by
  apply measurable_from_prod_countable_left
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).sub
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

theorem measurable_localizedFourierError {θ : E → ℂ} (hθ : Continuous θ) (R : ℝ) :
    Measurable (fun z : E × Triple => localizedFourierError θ R z.2 z.1) := by
  let f (z : (E × Triple) × X) :=
    (((z.1.2.1 - z.1.2.2.1) (fun i => ⌊R * z.2 i⌋) : ℝ) : ℂ) * testWeight θ R z.1.1 z.2
  have hfloor : Measurable (fun x : X => (fun i => ⌊R * x i⌋ : Site)) :=
    Measurable.of_eval fun i => ((measurable_const.mul (measurable_pi_apply i) :
      Measurable (fun x : X => R * x i))).floor
  have hfR : Measurable (fun z : (E × Triple) × X =>
      ((z.1.2.1 - z.1.2.2.1) (fun i => ⌊R * z.2 i⌋))) :=
    measurable_site_readout.comp ((measurable_snd.comp measurable_fst).prodMk (hfloor.comp measurable_snd))
  have hφ : Continuous (fun z : E × X => testWeight θ R z.1 z.2) := by
    have hc : Continuous (fun z : E × X => ⟪physical z.2, -z.1⟫) :=
      (continuous_physical.comp continuous_snd).inner continuous_fst.neg
    have hw : Continuous (fun z : E × X => wave (-z.1) (physical z.2)) := by
      unfold wave
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hc.const_mul (2 * Real.pi))).const_mul _)
    exact ((hθ.comp (continuous_physical.comp continuous_snd)).mul hw).const_mul _
  have hf : Measurable f :=
    (Complex.continuous_ofReal.measurable.comp hfR).mul
      (hφ.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure X))).measurable

private theorem spectral_test {θ : E → ℂ} (R : ℝ) (q : E) (p : X) :
    (∫ x, Complex.exp (-(Complex.I * ((∑ i, p i * (R * x i) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((∑ i, p i * Int.fract (R * x i) : ℝ) : ℂ)) * testWeight θ R q x) =
      (R * scale ^ 4 : ℝ) • (𝓕 fun z => θ z * angularCellWave R (-(toLp 2 p : E)) p z) q := by
  rw [fourier_as_wave]
  let F (z : E) := (θ z * angularCellWave R (-(toLp 2 p : E)) p z) * wave (-q) z
  change _ = (R * scale ^ 4 : ℝ) • ∫ z, F z
  rw [mul_smul, ← physical_integral F, ← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hlin : (∑ i, p i * (R * x i)) = -(2 * Real.pi * ⟪physical x, R • (-(toLp 2 p : E))⟫) := by
    conv_lhs => arg 2; ext i; rw [physical_coord x i]
    rw [inner_smul_right, inner_neg_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply', conj_trivial, mul_neg, neg_neg, scale]
    simp_rw [mul_comm (physical x _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfr (i : Fin 4) : R * x i = 2 * Real.pi * R * physical x i := by
    rw [physical_coord x i, scale]
    ring
  dsimp only [F, angularCellWave, testWeight, wave]
  rw [hlin, Complex.ofReal_neg, mul_neg, neg_neg]
  simp_rw [hfr]
  rw [Complex.real_smul]
  ring

private theorem combineLIntegrals {P : Measure Triple} [IsProbabilityMeasure P]
    {θ : E → ℂ} (hθ : Continuous θ) (R : ℝ) {s C : ℝ}
    (J : E → X → ℝ≥0∞) (hmJ : Measurable (Function.uncurry J))
    (hbound : ∀ q, (∫⁻ t, ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2) ∂P) ≤
      ENNReal.ofReal C * ∫⁻ p in brillouinZone, J q p) :
    (∫⁻ t, (∫⁻ q, windowWeight (-s) q *
        ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) ∂P) ≤
      ENNReal.ofReal C * ∫⁻ p in brillouinZone, ∫⁻ q, windowWeight (-s) q * J q p := by
  have hw : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
  have hme : Measurable (Function.uncurry fun t q =>
      windowWeight (-s) q * ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) :=
    (hw.comp measurable_snd).mul
      ((((measurable_localizedFourierError hθ R).comp measurable_swap).norm.pow_const 2).ennreal_ofReal)
  rw [lintegral_lintegral_swap hme.aemeasurable]
  have hJ' : Measurable (Function.uncurry fun q p => windowWeight (-s) q * J q p) :=
    (hw.comp measurable_fst).mul hmJ
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal C * ∫⁻ p in brillouinZone, windowWeight (-s) q * J q p := by
      apply lintegral_mono
      intro q
      dsimp only
      have hm : Measurable (fun t => ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) :=
        ((((measurable_localizedFourierError hθ R).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal)
      have hmq : Measurable (J q) := hmJ.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm, lintegral_const_mul _ hmq, mul_left_comm]
      exact mul_le_mul_right (hbound q) _
    _ = _ := by
      rw [lintegral_const_mul _ hJ'.lintegral_prod_right, lintegral_lintegral_swap hJ'.aemeasurable]

private theorem measurable_angularFourier {θ : E → ℂ} (hθ : Continuous θ) (R : ℝ) :
    Measurable (fun z : E × X =>
      (𝓕 fun x => θ x * angularCellWave R (-(toLp 2 z.2 : E)) z.2 x) z.1) := by
  simp_rw [fourier_as_wave]
  let U := (E × X) × E
  let v (z : U) := -(toLp 2 z.1.2 : E)
  have hv : Continuous v :=
    (((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.continuous.comp continuous_snd).comp
      continuous_fst).neg
  have hw (p : U → E) (hp : Continuous p) : Continuous (fun z : U => wave (p z) z.2) := by
    unfold wave
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_snd.inner hp).const_mul (2 * Real.pi))).const_mul _)
  have hphase : Measurable (fun z : U =>
      Complex.exp (Complex.I * ((∑ i, z.1.2 i * Int.fract (2 * Real.pi * R * z.2 i) : ℝ) : ℂ))) := by
    have hm : Measurable (fun z : U => ∑ i, z.1.2 i * Int.fract (2 * Real.pi * R * z.2 i)) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul (by
          have he : Measurable (fun z : U => z.2 i) :=
            (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable.comp measurable_snd
          exact (he.const_mul (2 * Real.pi * R)).fract)
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hm).const_mul _)
  have hj : Measurable (fun z : U => (θ z.2 * angularCellWave R (v z) z.1.2 z.2) *
      wave (-z.1.1) z.2) :=
    ((hθ.measurable.comp measurable_snd).mul (((hw _ (hv.const_smul R)).measurable).mul hphase)).mul
      (hw _ (continuous_fst.comp continuous_fst).neg).measurable
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))).measurable

private theorem nonneg_symbol (p : X) : 0 ≤ latticeSymbol p := by
  unfold latticeSymbol
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- The windowed lattice-field error satisfies the expected negative Sobolev
estimate of paper line 3391, uniformly over rescaled copies of the cutoff. -/
theorem gaussianCoupling_localizedFourier_uniform (h : GaussianCouplingBound.Stmt)
    (f : 𝓢(E, ℂ)) (hf : HasCompactSupport (⇑f : E → ℂ)) :
    ∃ g₀ > (0 : ℝ), ∀ s : ℝ, 1 < s → ∃ M > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ P : Measure Triple,
        IsProbabilityMeasure P ∧ IsShiftInvariant P ∧ P.map Prod.fst = criticalLaw g ∧
        IsCenteredGaussianField (P.map fun t => t.2.1)
          (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
        ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L R : ℝ), 1 ≤ L → 1 ≤ R →
          let θ := fun z : E => f (L⁻¹ • A (z - a))
          (∫⁻ t, (∫⁻ q, windowWeight (-s) q *
            ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) ∂P) ≤
          ENNReal.ofReal (M * L ^ 4 * ((g⁻¹ + Real.log R)⁻¹) ^ 2) := by
  obtain ⟨g₀, hg₀, C, hC, hbound⟩ := gaussianCoupling_cellIntegral h
  refine ⟨min g₀ 1, lt_min hg₀ zero_lt_one, fun s hs => ?_⟩
  obtain ⟨B, hB, hwin⟩ := localizedPeriodicWindow f hf (zero_le_one.trans hs.le)
  obtain ⟨D, hD, hspec⟩ := logarithmicSpectralBound hs
  let M := C * (B + 1) * (scale ^ 4) ^ 2 * D
  refine ⟨M, mul_pos (mul_pos (mul_pos hC (by positivity)) (pow_pos (pow_pos scale_pos _) _)) hD, fun g hg hg' => ?_⟩
  obtain ⟨hd, P, hP, hshift, hfirst, hfree, hb⟩ := hbound g hg (hg'.trans (min_le_left _ _))
  let _ : IsProbabilityMeasure P := hP
  refine ⟨hd, P, hP, hshift, hfirst, hfree, fun A a L R hL hR => ?_⟩
  let θ (z : E) := f (L⁻¹ • A (z - a))
  have hsub : Continuous (fun z : E => z - a) := continuous_id.sub continuous_const
  have hθ : Continuous θ := f.continuous.comp ((A.continuous.comp hsub).const_smul L⁻¹)
  have hc : HasCompactSupport θ := by
    have hL₀ : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
    let e := ((Homeomorph.addRight (-a)).trans A.toHomeomorph).trans
      (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL₀))
    exact hf.comp_homeomorph e
  let T (q : E) (p : X) := (𝓕 fun z => θ z * angularCellWave R (-(toLp 2 p : E)) p z) q
  let W (p : X) := (latticeSymbol p)⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹
  let S := (R * scale ^ 4) ^ 2
  have hW (p : X) : 0 ≤ W p := by
    dsimp [W]
    exact mul_nonneg (inv_nonneg.mpr (nonneg_symbol p)) (inv_nonneg.mpr (sq_nonneg _))
  let J (q : E) (p : X) := ENNReal.ofReal (‖T q p‖ ^ 2) * ENNReal.ofReal (S * W p)
  have hmW : Measurable (fun p => ENNReal.ofReal (S * W p)) := by
    unfold W latticeSymbol euclidNorm
    fun_prop
  have hmJ : Measurable (Function.uncurry J) :=
    (((measurable_angularFourier hθ R).norm.pow_const 2).ennreal_ofReal).mul (hmW.comp measurable_snd)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hstep (q : E) : (∫⁻ t, ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2) ∂P) ≤
      ENNReal.ofReal C * ∫⁻ p in brillouinZone, J q p := by
    obtain ⟨hi, hci⟩ := testWeight_integrable hθ hc R q
    refine (hb R hi hci).2.trans_eq ?_
    congr 1
    apply lintegral_congr
    intro p
    rw [spectral_test, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    unfold J W S T
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [div_eq_mul_inv]
    ring
  change (∫⁻ t, (∫⁻ q, windowWeight (-s) q *
    ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) ∂P) ≤ _
  refine (combineLIntegrals hθ R J hmJ hstep).trans ?_
  have hw : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
  have hpwin (p : X) (hp : p ∈ brillouinZone) :
      (∫⁻ q, windowWeight (-s) q * ENNReal.ofReal (‖T q p‖ ^ 2)) ≤
      ENNReal.ofReal (B * L ^ 4) * windowWeight (-s) (R • (toLp 2 p : E)) := by
    have hpn : ofLp (-(toLp 2 p : E)) ∈ brillouinZone :=
      ⟨fun i => neg_le_neg (hp.2 i), fun i => neg_le.mpr (hp.1 i)⟩
    have hh := hwin A a L R hL hR (-(toLp 2 p : E)) hpn p
    simp only [windowWeight, smul_neg, norm_neg] at hh ⊢
    exact hh
  have hpoint (p : X) (hp : p ∈ brillouinZone) :
      (∫⁻ q, windowWeight (-s) q * J q p) ≤
      ENNReal.ofReal (B * L ^ 4 * (scale ^ 4) ^ 2) * ENNReal.ofReal
        (R ^ 2 * (1 + ‖R • (toLp 2 p : E)‖ ^ 2) ^ (-s) / latticeSymbol p *
          ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) := by
    have hm (p : X) : Measurable (fun q => ENNReal.ofReal (‖T q p‖ ^ 2)) :=
      ((((measurable_angularFourier hθ R).comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal)
    calc
      _ = (∫⁻ q, windowWeight (-s) q * ENNReal.ofReal (‖T q p‖ ^ 2)) * ENNReal.ofReal (S * W p) := by
        simp_rw [J, ← mul_assoc, mul_comm _ (ENNReal.ofReal (S * W p))]
        have hmq : Measurable (fun q => windowWeight (-s) q * ENNReal.ofReal (‖T q p‖ ^ 2)) :=
          hw.mul (hm p)
        rw [lintegral_const_mul _ hmq]
      _ ≤ (ENNReal.ofReal (B * L ^ 4) * windowWeight (-s) (R • (toLp 2 p : E))) *
          ENNReal.ofReal (S * W p) := mul_le_mul_left (hpwin p hp) _
      _ = _ := by
        unfold windowWeight
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * L ^ 4),
          ← ENNReal.ofReal_mul (by positivity)]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * L ^ 4 * (scale ^ 4) ^ 2)]
        congr 1
        unfold W S
        rw [div_eq_mul_inv]
        ring
  have hdom := setLIntegral_mono' (μ := (volume : Measure X))
    (isClosed_Icc.measurableSet : MeasurableSet brillouinZone) hpoint
  apply le_trans (mul_le_mul_right hdom _)
  rw [lintegral_const_mul _ (by unfold latticeSymbol euclidNorm; fun_prop : Measurable fun p : X =>
    ENNReal.ofReal (R ^ 2 * (1 + ‖R • (toLp 2 p : E)‖ ^ 2) ^ (-s) / latticeSymbol p *
      ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹))]
  refine (mul_le_mul_right (mul_le_mul_right (hspec g R hg (hg'.trans (min_le_right _ _)) hR) _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * L ^ 4 * (scale ^ 4) ^ 2),
    ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [M]
  calc
    _ = C * B * (scale ^ 4) ^ 2 * D * L ^ 4 * (g⁻¹ + Real.log R)⁻¹ ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end Phi44.Proofs.W2
