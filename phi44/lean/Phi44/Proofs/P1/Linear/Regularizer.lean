module

public import Phi44.Defs.P1b.Dynamics
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A Hilbert norm on Schwartz tests

Polynomial weights in position and Fourier space give a test map into
Fourier (L²). Its reconstruction has bounded point evaluations whose
norms decay in position, which is the trace estimate needed for Gaussian
realisations.
-/

open Filter MeasureTheory FourierTransform Real
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff SchwartzMap FourierTransform ComplexConjugate

namespace Phi44.Proofs.Linear

/-- Frequency-space Hilbert tests for the distribution-valued realisation. -/
public noncomputable abbrev RegularizedFrequency := Lp ℂ 2 (volume : Measure Space)

private noncomputable def polyWeight (x : Space) : ℝ := (1 + ‖x‖ ^ 2) ^ (3 : ℕ)

public noncomputable def polyWeightInv (x : Space) : ℝ := (polyWeight x)⁻¹

private theorem polyWeight_pos (x : Space) : 0 < polyWeight x := by unfold polyWeight; positivity

private theorem polyWeight_growth : polyWeight.HasTemperateGrowth := by unfold polyWeight; fun_prop

private theorem polyWeightInv_eq_rpow (x : Space) :
    polyWeightInv x = (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
  rw [polyWeightInv, polyWeight, Real.rpow_neg (by positivity)]
  norm_num

private theorem polyWeightInv_growth : polyWeightInv.HasTemperateGrowth := by
  simp_rw [show polyWeightInv = fun x => (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) from funext polyWeightInv_eq_rpow]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (-3)

public theorem polyWeightInv_nonneg (x : Space) : 0 ≤ polyWeightInv x :=
  inv_nonneg.mpr (polyWeight_pos x).le

public theorem polyWeightInv_le_one (x : Space) : polyWeightInv x ≤ 1 := by
  unfold polyWeightInv polyWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg ‖x‖)))

public theorem polyWeightInv_measurable : Measurable polyWeightInv :=
  polyWeightInv_growth.1.continuous.measurable

public theorem polyWeightInv_integrable : Integrable polyWeightInv := by
  simp_rw [show polyWeightInv = fun x => (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) from funext polyWeightInv_eq_rpow]
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) (r := 6)
    (by rw [finrank_euclideanSpace_fin]; norm_num) using 1
  norm_num

public theorem polyWeightInv_memLp : MemLp polyWeightInv 2 volume := by
  apply (memLp_two_iff_integrable_sq polyWeightInv_growth.1.continuous.aestronglyMeasurable).mpr
  have hh (x : Space) : polyWeightInv x ^ 2 = (1 + ‖x‖ ^ 2) ^ (-12 / 2 : ℝ) := by
    rw [polyWeightInv_eq_rpow, ← Real.rpow_mul_natCast (show 0 ≤ (1 : ℝ) + ‖x‖ ^ 2 by positivity)]
    norm_num
  simp_rw [hh]
  exact integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) (r := 12)
    (by rw [finrank_euclideanSpace_fin]; norm_num)

private noncomputable def spatialWeighted : SchwartzTestFn →L[ℝ] 𝓢(Space, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM ∘L SchwartzMap.smulLeftCLM ℝ polyWeight

private noncomputable def weightedFourier : SchwartzTestFn →L[ℝ] 𝓢(Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ polyWeight ∘L fourierCLM ℝ 𝓢(Space, ℂ) ∘L spatialWeighted

/-- Apply the polynomial spatial weight, transform, then apply the polynomial frequency weight. -/
public noncomputable def regularizedTest : SchwartzTestFn →L[ℝ] RegularizedFrequency :=
  SchwartzMap.toLpCLM ℝ ℂ 2 volume ∘L weightedFourier

private noncomputable def frequencyAtom (x q : Space) : ℂ :=
  ((polyWeightInv x * polyWeightInv q : ℝ) : ℂ) *
    Complex.exp ((↑(-2 * π * ⟪q, x⟫_ℝ) : ℂ) * Complex.I)

private theorem norm_frequencyAtom (x q : Space) :
    ‖frequencyAtom x q‖ = polyWeightInv x * polyWeightInv q := by
  rw [frequencyAtom, norm_mul, Complex.norm_real, Real.norm_of_nonneg,
    Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]
  exact mul_nonneg (inv_nonneg.mpr (polyWeight_pos x).le) (inv_nonneg.mpr (polyWeight_pos q).le)

private theorem frequencyAtom_measurable : Measurable (fun z : Space × Space => frequencyAtom z.1 z.2) := by
  have hw := polyWeightInv_growth.1.continuous.measurable
  unfold frequencyAtom
  fun_prop

private theorem frequencyAtom_memLp (x : Space) : MemLp (frequencyAtom x) 2 volume := by
  refine (polyWeightInv_memLp.const_smul (polyWeightInv x)).of_le
    (frequencyAtom_measurable.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ ?_)
  intro q
  rw [norm_frequencyAtom]
  exact le_abs_self _

private noncomputable def evalAtom (x : Space) : RegularizedFrequency :=
  (frequencyAtom_memLp x).toLp (frequencyAtom x)

/-- A bounded position evaluation on Fourier (L²), including the inverse spatial weight. -/
public noncomputable def reconstructEval (x : Space) : RegularizedFrequency →L[ℝ] ℝ :=
  Complex.reCLM ∘L (innerSL ℂ (evalAtom x)).restrictScalars ℝ

private theorem norm_evalAtom_le (x : Space) :
    ‖evalAtom x‖ ≤ polyWeightInv x * ‖polyWeightInv_memLp.toLp polyWeightInv‖ := by
  let y := (polyWeightInv_memLp.const_smul (polyWeightInv x)).toLp
    (polyWeightInv x • polyWeightInv)
  have he : ‖evalAtom x‖ ≤ ‖y‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
    apply eLpNorm_mono_ae
    · exact Lp.aestronglyMeasurable _
    filter_upwards [(frequencyAtom_memLp x).coeFn_toLp,
      (polyWeightInv_memLp.const_smul (polyWeightInv x)).coeFn_toLp] with q hq hq'
    change ‖evalAtom x q‖ ≤ ‖y q‖
    rw [show evalAtom x q = frequencyAtom x q from hq, show y q = _ from hq', norm_frequencyAtom]
    exact le_abs_self _
  rw [show y = polyWeightInv x • polyWeightInv_memLp.toLp polyWeightInv by exact MemLp.toLp_const_smul _ _,
    norm_smul, Real.norm_of_nonneg (show 0 ≤ polyWeightInv x from inv_nonneg.mpr (polyWeight_pos x).le)] at he
  exact he

public theorem reconstructEval_norm_le :
    ∃ C ≥ (0 : ℝ), ∀ x : Space, ‖reconstructEval x‖ ≤ C * polyWeightInv x := by
  refine ⟨_, norm_nonneg (polyWeightInv_memLp.toLp polyWeightInv), fun x => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (polyWeight_pos x).le))
  intro u
  change |(⟪evalAtom x, u⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  change ‖evalAtom x‖ * ‖u‖ ≤ (‖polyWeightInv_memLp.toLp polyWeightInv‖ * polyWeightInv x) * ‖u‖
  rw [mul_comm ‖polyWeightInv_memLp.toLp polyWeightInv‖ (polyWeightInv x)]
  exact mul_le_mul_of_nonneg_right (norm_evalAtom_le x) (norm_nonneg u)

private theorem reconstructEval_integral (x : Space) (u : RegularizedFrequency) :
    reconstructEval x u = (∫ q, conj (frequencyAtom x q) * u q).re := by
  unfold reconstructEval
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
  change (⟪evalAtom x, u⟫_ℂ).re = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(frequencyAtom_memLp x).coeFn_toLp] with q hq
  change ⟪evalAtom x q, u q⟫_ℂ = _
  rw [show evalAtom x q = frequencyAtom x q from hq, RCLike.inner_apply']

public theorem reconstructEval_measurable (u : RegularizedFrequency) :
    Measurable (fun x => reconstructEval x u) := by
  simp_rw [reconstructEval_integral]
  have h : Measurable (fun p : Space × Space => conj (frequencyAtom p.1 p.2) * u p.2) :=
    (Complex.continuous_conj.measurable.comp frequencyAtom_measurable).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  exact Complex.continuous_re.measurable.comp h.stronglyMeasurable.integral_prod_right'.measurable

/-- The reconstruction recovers the original pointwise Schwartz test. -/
@[simp] public theorem reconstructEval_regularizedTest (f : SchwartzTestFn) (x : Space) :
    reconstructEval x (regularizedTest f) = f x := by
  rw [reconstructEval_integral]
  have h : (fun q => conj (frequencyAtom x q) * regularizedTest f q) =ᵐ[volume]
      fun q => (polyWeightInv x : ℂ) *
        (Complex.exp ((↑(2 * π * ⟪q, x⟫_ℝ) : ℂ) * Complex.I) * (𝓕 (spatialWeighted f)) q) := by
    have hc : (regularizedTest f : Space → ℂ) =ᵐ[volume] weightedFourier f :=
      SchwartzMap.coeFn_toLp (weightedFourier f) 2 volume
    filter_upwards [hc] with q hq
    rw [hq]
    let k : ℝ := 2 * π * ⟪q, x⟫_ℝ
    have hexp : conj (Complex.exp ((↑(-k) : ℂ) * Complex.I)) =
        Complex.exp ((↑k : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul_neg]
    have hn : -2 * π * ⟪q, x⟫_ℝ = -k := by dsimp [k]; ring
    rw [frequencyAtom, hn]
    simp only [map_mul, Complex.conj_ofReal, hexp, weightedFourier, ContinuousLinearMap.comp_apply,
      fourierCLM_apply, SchwartzMap.smulLeftCLM_apply_apply polyWeight_growth, Complex.real_smul,
      Complex.ofReal_mul]
    have hw : (polyWeightInv q : ℂ) * (polyWeight q : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (polyWeight_pos q).ne'
    have hk : (k : ℂ) = ((2 : ℝ) : ℂ) * (π : ℂ) * (⟪q, x⟫_ℝ : ℂ) := by
      simp only [k, Complex.ofReal_mul]
    rw [← hk]
    change _ = (polyWeightInv x : ℂ) *
      (Complex.exp ((↑k : ℂ) * Complex.I) * (𝓕 (spatialWeighted f)) q)
    generalize Complex.exp ((↑k : ℂ) * Complex.I) = b
    generalize (𝓕 (spatialWeighted f)) q = c
    calc
      _ = ((polyWeightInv q : ℂ) * (polyWeight q : ℂ)) * ((polyWeightInv x : ℂ) * (b * c)) := by ring
      _ = _ := by rw [hw, one_mul]
  let u : 𝓢(Space, ℂ) := 𝓕 (spatialWeighted f)
  have hi := Real.fourierInv_eq' (⇑u) x
  simp only [smul_eq_mul] at hi
  rw [integral_congr_ae h, integral_const_mul]
  change ((polyWeightInv x : ℂ) * (∫ q, Complex.exp ((↑(2 * π * ⟪q, x⟫_ℝ) : ℂ) *
    Complex.I) * u q)).re = f x
  rw [← hi]
  change ((polyWeightInv x : ℂ) * (𝓕⁻ ((𝓕 (spatialWeighted f) : 𝓢(Space, ℂ)) : Space → ℂ)) x).re = f x
  rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  simp only [spatialWeighted, ContinuousLinearMap.comp_apply, SchwartzMap.postcompCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply polyWeight_growth, smul_eq_mul, Complex.ofRealCLM_apply,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, polyWeightInv,
    inv_mul_cancel₀ (polyWeight_pos x).ne', one_mul]

end Phi44.Proofs.Linear
