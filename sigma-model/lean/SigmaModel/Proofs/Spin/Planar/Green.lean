module

public import SigmaModel.Proofs.Spin.Planar.Remainder
public import SigmaModel.Proofs.Spin.Planar.Algebra
import SigmaModel.Proofs.Loc.LogDetCorrection.Integrability
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Fourier inversion for planar zero-mass rows

For the planar limit at L3789–L3794, the Fourier quotient of a row with first
absolute moment is integrable. Its inverse Fourier coefficients tend to zero.
-/

public section

namespace SigmaModel.SpinPlanar

open MeasureTheory Filter Set ObsFold
open scoped Real FourierTransform Topology

noncomputable section

def momentum (q : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => 2 * Real.pi * q i

def mode (q : Fin 2 → ℝ) (x : Lattice) : ℂ :=
  Bg.latticeWave (fun i => (momentum q i : ℂ)) x

private theorem momentum_continuous : Continuous momentum := by
  unfold momentum
  fun_prop

theorem mode_norm (q : Fin 2 → ℝ) (x : Lattice) : ‖mode q x‖ = 1 :=
  wave_norm _ _

private theorem mode_continuous (x : Lattice) : Continuous (fun q => mode q x) :=
  (wave_continuous x).comp momentum_continuous

theorem mode_add (q : Fin 2 → ℝ) (x y : Lattice) :
    mode q (x + y) = mode q x * mode q y := wave_add _ _ _

theorem mode_neg (q : Fin 2 → ℝ) (x : Lattice) : mode q (-x) = star (mode q x) := by
  change _ = (starRingEnd ℂ) _
  rw [mode, mode, wave_eq, wave_eq, ← Complex.exp_conj]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem momentum_norm (q : Fin 2 → ℝ) : ‖momentum q‖ = (2 * Real.pi) * ‖q‖ := by
  change ‖(2 * Real.pi) • q‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

def greenDensity (κ : Lattice → ℝ) (u : Lattice → ℂ) (q : Fin 2 → ℝ) : ℂ :=
  spinRowFourier u (momentum q) / (formSymbol κ (momentum q) : ℂ)

def greenField (κ : Lattice → ℝ) (u : Lattice → ℂ) (x : Lattice) : ℂ :=
  ∫ q in Bg.unitMomentumCube, greenDensity κ u q * mode q x

theorem greenDensity_integrable {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {u : Lattice → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hu : Summable fun y => ‖u y‖) (hz : HasSum u 0)
    (hm : ∀ s : Finset Lattice, ∑ y ∈ s, euclNorm y * ‖u y‖ ≤ A) :
    IntegrableOn (greenDensity κ u) Bg.unitMomentumCube := by
  let d := F.lower * (4 / Real.pi ^ 2)
  have hd : 0 < d := mul_pos F.lower_pos (by positivity)
  have hmeas : Measurable (greenDensity κ u) := by
    have hn := (row_fourier_continuous hu).comp momentum_continuous
    have hk := (LocLogDetCorrectionAnalysis.formSymbol_continuous hκ).comp momentum_continuous
    unfold greenDensity
    fun_prop
  have hinv : IntegrableOn (fun q : Fin 2 → ℝ => ‖q‖⁻¹) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1) (by simp) (by norm_num)
      (Eventually.of_forall fun q => ?_) (by fun_prop)
    simp [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
  have hs : Bg.unitMomentumCube ⊆ Metric.ball (0 : Fin 2 → ℝ) 1 := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ (show (1 / 2 : ℝ) < 1 by norm_num)
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    exact abs_le.mpr ⟨by linarith [hq.1 i], hq.2 i⟩
  let D := 2 * A / (d * (2 * Real.pi))
  refine ((hinv.mono_set hs).const_mul D).mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun q hq => ?_)
  let p := momentum q
  have hk : d * ‖p‖ ^ 2 ≤ formSymbol κ p := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (LocLogDetCorrectionAnalysis.latticeSymbol_norm_lower p (cube_momentum_bound hq))
      F.lower_pos.le).trans (hκ.elliptic p (cube_momentum_bound hq)).1
  have hD : 0 ≤ D := by unfold D; positivity
  by_cases hzero : q = 0
  · subst q
    simp [greenDensity, momentum, spinRowFourier, Bg.latticeWave, hz.tsum_eq]
  have hqpos := norm_pos_iff.mpr hzero
  have hpn : ‖p‖ = (2 * Real.pi) * ‖q‖ := momentum_norm q
  have hppos : 0 < ‖p‖ := by rw [hpn]; positivity
  have hb : 0 < d * ‖p‖ ^ 2 := by positivity
  rw [greenDensity, norm_div, Complex.norm_real, Real.norm_of_nonneg (hb.le.trans hk)]
  change ‖spinRowFourier u p‖ / formSymbol κ p ≤ D * ‖q‖⁻¹
  calc
    _ ≤ (2 * ‖p‖ * A) / (d * ‖p‖ ^ 2) :=
      (div_le_div_of_nonneg_left (norm_nonneg _) hb hk).trans
        (div_le_div_of_nonneg_right
          (row_fourier_le hu hz (o := 0) (by simpa only [sub_zero] using hm) p) hb.le)
    _ = _ := by
      rw [hpn]
      dsimp only [D]
      field_simp


private def frequency (x : Lattice) : StrongDual ℝ (Fin 2 → ℝ) :=
  ∑ i : Fin 2, (-(x i : ℝ)) • ContinuousLinearMap.proj i

private theorem frequency_apply (x : Lattice) (q : Fin 2 → ℝ) :
    frequency x q = ∑ i, -(x i : ℝ) * q i := by
  simp [frequency, add_comm]

private theorem frequency_cofinite :
    Tendsto frequency (cofinite : Filter Lattice) (cocompact _) := by
  rw [← cocompact_eq_cofinite]
  apply tendsto_cocompact_cocompact_of_norm
  refine fun r => ⟨r, fun x hx => hx.trans_le ?_⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let e : Fin 2 → ℝ := Pi.single i 1
  have h (j : Fin 2) : ‖e j‖ ≤ 1 := by
    by_cases he : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne he]
  have hb : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr h
  have he : frequency x e = -(x i : ℝ) := by
    rw [frequency_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · simp
  simpa only [he, norm_neg, Real.norm_eq_abs, Int.norm_eq_abs, Int.cast_abs] using
    ((frequency x).le_opNorm e).trans
      (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem greenField_cofinite (κ : Lattice → ℝ) (u : Lattice → ℂ) :
    Tendsto (greenField κ u) (cofinite : Filter Lattice) (𝓝 0) := by
  let f := Bg.unitMomentumCube.indicator (greenDensity κ u)
  have h := (tendsto_integral_exp_smul_cocompact f volume).comp frequency_cofinite
  convert h using 1
  funext x
  rw [greenField, ← integral_indicator (s := Bg.unitMomentumCube) measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ Bg.unitMomentumCube
  · have he : mode q x = 𝐞 (-frequency x q) := by
      rw [mode, wave_eq, frequency_apply, Real.fourierChar_apply]
      congr 1
      simp only [momentum, Fin.sum_univ_two]
      push_cast
      ring
    simp [hq, f, he, Circle.smul_def, smul_eq_mul, mul_comm]
  · simp [hq, f]

private theorem integral_mode (z : Lattice) :
    (∫ q in Bg.unitMomentumCube, mode q z) = if z = 0 then 1 else 0 := by
  classical
  have hbox : {q : Fin 2 → ℝ | ∀ i, q i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =ᵐ[volume]
      Bg.unitMomentumCube := by
    have h : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    simp only [h, ← Set.mem_univ_pi, Set.ofPred_mem_eq, volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2))) 0 z
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, map_one, eq_comm (a := (0 : Lattice))] at h
  rw [UnitAddTorus.integral_preimage _ (fun _ => -1 / 2), setIntegral_congr_set hbox] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    mode, Bg.latticeWave, Finset.mul_sum, Complex.exp_sum, momentum, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

private theorem integral_series {Y : Type} [Countable Y] {a : Y → ℂ}
    (ha : Summable fun y => ‖a y‖) {f : (Fin 2 → ℝ) → ℂ}
    (hf : IntegrableOn f Bg.unitMomentumCube) (z : Y → Lattice) :
    (∫ q in Bg.unitMomentumCube, ∑' y, a y * (f q * mode q (z y))) =
      ∑' y, a y * (∫ q in Bg.unitMomentumCube, f q * mode q (z y)) := by
  have hi (y : Y) : IntegrableOn (fun q => a y * (f q * mode q (z y))) Bg.unitMomentumCube := by
    apply (hf.norm.const_mul ‖a y‖).mono'
    · exact (hf.aestronglyMeasurable.mul (mode_continuous (z y)).aestronglyMeasurable).const_mul _
    · exact Eventually.of_forall fun q => by simp [mode_norm]
  rw [← integral_tsum_of_summable_integral_norm hi]
  · congr 1
    funext y
    exact integral_const_mul _ _
  · simp only [norm_mul, mode_norm, mul_one, integral_const_mul]
    exact ha.mul_right _

private theorem rowFourier_mode (u : Lattice → ℂ) (q : Fin 2 → ℝ) :
    spinRowFourier u (momentum q) = ∑' y, u y * mode q (-y) := by
  unfold spinRowFourier
  congr 1
  funext y
  simp only [mode, Bg.latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

private theorem inverse_rowFourier {u : Lattice → ℂ} (hu : Summable fun y => ‖u y‖) (x : Lattice) :
    (∫ q in Bg.unitMomentumCube, spinRowFourier u (momentum q) * mode q x) = u x := by
  classical
  simp only [rowFourier_mode, ← tsum_mul_right, mul_assoc, ← mode_add, neg_add_eq_sub]
  have he := integral_series hu (f := fun _ => (1 : ℂ))
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) (fun y => x - y)
  simp only [one_mul] at he
  rw [he]
  simp only [integral_mode, sub_eq_zero]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [Ne.symm hy]

private theorem density_times_symbol {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {u : Lattice → ℂ} (hz : HasSum u 0)
    {q : Fin 2 → ℝ} (hq : q ∈ Bg.unitMomentumCube) :
    greenDensity κ u q * (formSymbol κ (momentum q) : ℂ) =
      spinRowFourier u (momentum q) := by
  by_cases h : q = 0
  · subst q
    simp [greenDensity, momentum, spinRowFourier, Bg.latticeWave, hz.tsum_eq]
  have hp : momentum q ≠ 0 := by
    have hn : 0 < ‖momentum q‖ := by
      rw [momentum_norm]
      exact mul_pos (by positivity) (norm_pos_iff.mpr h)
    exact norm_pos_iff.mp hn
  have hk := LocLogDetCorrectionAnalysis.formSymbol_cube_pos hκ (cube_momentum_bound hq) hp
  exact div_mul_cancel₀ _ (by exact_mod_cast hk.ne')

theorem greenField_solves {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {u : Lattice → ℂ} (hu : Summable fun y => ‖u y‖) (hz : HasSum u 0)
    (hi : IntegrableOn (greenDensity κ u) Bg.unitMomentumCube) :
    fieldAction (convKer κ) (greenField κ u) = u := by
  have hk := FreeStep.summable_abs_of_decay F.rate_pos.le hκ.decay
  funext x
  rw [fieldAction, ← (Equiv.addLeft x).tsum_eq]
  change (∑' y, (κ (x + y - x) : ℂ) * greenField κ u (x + y)) = _
  simp only [add_sub_cancel_left]
  simp only [greenField]
  rw [← integral_series (by simpa using hk) hi]
  rw [← inverse_rowFourier hu x]
  apply setIntegral_congr_fun measurableSet_Icc
  intro q hq
  have ht :
      (∑' y, (κ y : ℂ) * (greenDensity κ u q * mode q (x + y))) =
        (greenDensity κ u q * (∑' y, (κ y : ℂ) * mode q y)) * mode q x := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext y
    rw [mode_add]
    ring
  have hsym : (∑' y, (κ y : ℂ) * mode q y) = (formSymbol κ (momentum q) : ℂ) :=
    FreeStep.waveSymbol_real (FreeStep.even_of_turn hκ.turn) hk _
  change (∑' y, (κ y : ℂ) * (greenDensity κ u q * mode q (x + y))) =
    spinRowFourier u (momentum q) * mode q x
  rw [ht, hsym, density_times_symbol hκ hz hq]

theorem greenField_energy (κ : Lattice → ℝ) {u : Lattice → ℂ}
    (hu : Summable fun y => ‖u y‖) (hi : IntegrableOn (greenDensity κ u) Bg.unitMomentumCube) :
    fieldPair u (greenField κ u) =
      ∫ q in Bg.unitMomentumCube, spinFourierEnergy (formSymbol κ) (spinRowFourier u) q := by
  have hc : IntegrableOn (fun q => star (greenDensity κ u q)) Bg.unitMomentumCube :=
    Complex.conjLIE.toContinuousLinearMap.integrable_comp hi
  have he (y : Lattice) :
      star (greenField κ u y) =
        ∫ q in Bg.unitMomentumCube, star (greenDensity κ u q) * mode q (-y) := by
    simp only [greenField, mode_neg, Complex.star_def, ← integral_conj, map_mul]
  have hpoint (q : Fin 2 → ℝ) :
      (∑' y, u y * (star (greenDensity κ u q) * mode q (-y))) =
        spinRowFourier u (momentum q) * star (greenDensity κ u q) := by
    rw [rowFourier_mode, ← tsum_mul_right]
    congr 1
    funext y
    ring
  have hb (q : Fin 2 → ℝ) : ‖spinRowFourier u (momentum q)‖ ≤ ∑' y, ‖u y‖ := by
    rw [rowFourier_mode]
    have hs : Summable (fun y => ‖u y * mode q (-y)‖) := by
      simpa only [norm_mul, mode_norm, mul_one] using hu
    simpa only [norm_mul, mode_norm, mul_one] using norm_tsum_le_tsum_norm hs
  have hint : IntegrableOn (fun q => spinRowFourier u (momentum q) * star (greenDensity κ u q))
      Bg.unitMomentumCube := by
    refine (hi.norm.const_mul (∑' y, ‖u y‖)).mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (((row_fourier_continuous hu).comp momentum_continuous).aestronglyMeasurable.mul
        hc.aestronglyMeasurable)
    · simpa only [norm_mul, norm_star] using
        mul_le_mul_of_nonneg_right (hb q) (norm_nonneg (greenDensity κ u q))
  simp only [fieldPair, he, ← integral_series hu hc (fun y => -y), hpoint]
  refine (integral_re hint).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with q
  simp only [greenDensity, Complex.star_def, map_div₀, Complex.conj_ofReal,
    ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ((↑(‖spinRowFourier u (momentum q)‖ ^ 2) : ℂ) / ↑(formSymbol κ (momentum q))).re = _
  rw [Complex.div_ofReal_re, Complex.ofReal_re]
  rfl

end

end SigmaModel.SpinPlanar
