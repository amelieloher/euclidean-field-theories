module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Exponential moment of a Gaussian squared norm

The Gaussian moment in Step 1 of the proof of Lemma 9.11.
Integrating against an auxiliary product of variance-`1/2` normals turns the
squared norm into an integral of linear exponential moments.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZ.ForecastOne

private theorem lintegral_exp_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂P =
      ENNReal.ofReal (Real.exp (variance X P / 2)) := by
  have hmap : HasLaw X (gaussianReal 0 (variance X P).toNNReal) P :=
    ⟨hX.aemeasurable, by rw [hX.map_eq_gaussianReal, hmean]⟩
  have hi : Integrable (fun ω => Real.exp (X ω)) P := by
    have he := integrable_exp_mul_gaussianReal (μ := 0) (v := (variance X P).toNNReal) 1
    rw [← hmap.map_eq] at he
    have hcomp := he.comp_aemeasurable hX.aemeasurable
    change Integrable (fun ω => Real.exp (1 * X ω)) P at hcomp
    simpa only [one_mul] using hcomp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simpa only [mgf, one_mul, zero_mul, one_pow, mul_one, zero_add,
    Real.coe_toNNReal _ (variance_nonneg _ _)] using mgf_gaussianReal hmap 1

private theorem halfGaussian_square :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 (1 / 2)) ∧
    (∫ x, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 (1 / 2)) = Real.sqrt (4 / 3) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hthree : (2 / 3 : ℝ≥0) ≠ 0 := by norm_num
  have he (x : ℝ) :
      gaussianPDFReal 0 (1 / 2) x * Real.exp (x ^ 2 / 4) =
      Real.sqrt (4 / 3) * gaussianPDFReal 0 (2 / 3) x := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      mul_assoc, ← Real.exp_add]
    rw [show -(x ^ 2) / (2 * (1 / 2)) + x ^ 2 / 4 =
      -(x ^ 2) / (2 * (2 / 3)) by ring]
    have hp := Real.pi_pos
    rw [show 2 * (Real.pi * (1 / 2)) = Real.pi by ring,
      show 2 * (Real.pi * (2 / 3)) = (4 / 3) * Real.pi by ring, Real.sqrt_mul (by norm_num)]
    field_simp [Real.sqrt_ne_zero'.2 hp, Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 4 / 3)]
  let w : ℝ → ℝ≥0 := fun x => (gaussianPDFReal 0 (1 / 2) x).toNNReal
  have hw : Measurable w := (measurable_gaussianPDFReal _ _).real_toNNReal
  have hw' : gaussianPDF 0 (1 / 2) = fun x => (w x : ℝ≥0∞) := by
    funext x
    change ENNReal.ofReal (gaussianPDFReal 0 (1 / 2) x) = _
    rfl
  have he' : (fun x : ℝ => w x • Real.exp (x ^ 2 / 4)) =
      fun x => Real.sqrt (4 / 3) * gaussianPDFReal 0 (2 / 3) x := by
    funext x
    change ((gaussianPDFReal 0 (1 / 2) x).toNNReal : ℝ) * Real.exp (x ^ 2 / 4) = _
    rw [Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), he]
  rw [gaussianReal_of_var_ne_zero _ hv, hw']
  constructor
  · rw [integrable_withDensity_iff_integrable_smul hw, he']
    exact (integrable_gaussianPDFReal _ _).const_mul _
  · rw [integral_withDensity_eq_integral_smul hw _, he',
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hthree, mul_one]

/-- A centered Gaussian family whose covariance is bounded by half the identity. -/
public theorem lintegral_exp_sum_sq_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i))
    (hGaussian : ∀ u : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, u i * X i ω) P)
    (hmean : ∀ u : ι → ℝ, (∫ ω, ∑ i, u i * X i ω ∂P) = 0)
    (hvar : ∀ u : ι → ℝ, variance (fun ω => ∑ i, u i * X i ω) P ≤ (∑ i, u i ^ 2) / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, X i ω ^ 2) / 4)) ∂P ≤
      ENNReal.ofReal (Real.sqrt (4 / 3)) ^ Fintype.card ι := by
  let G := gaussianReal 0 (1 / 2)
  let A : Measure (ι → ℝ) := Measure.pi fun _ => G
  let f : Ω × (ι → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (∑ i, p.2 i * X i p.1))
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
      ((hXm i).comp measurable_fst)))
  have haux (ω : Ω) : ∫⁻ u, f (ω, u) ∂A =
      ENNReal.ofReal (Real.exp ((∑ i, X i ω ^ 2) / 4)) := by
    let g : ι → ℝ → ℝ := fun i r => Real.exp (X i ω * r)
    have hg (i : ι) : Integrable (g i) G := integrable_exp_mul_gaussianReal _
    have hprod (u : ι → ℝ) : Real.exp (∑ i, u i * X i ω) = ∏ i, g i (u i) := by
      simp only [g, ← Real.exp_sum, mul_comm (X _ _)]
    simp_rw [f, hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hg)
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    congr 1
    rw [integral_fintype_prod_eq_prod g]
    have hmgf (i : ι) : (∫ x, g i x ∂G) = Real.exp (X i ω ^ 2 / 4) := by
      change mgf (fun x => x) G (X i ω) = _
      rw [mgf_fun_id_gaussianReal]
      change Real.exp (0 * X i ω + ((1 / 2 : ℝ≥0) : ℝ) * X i ω ^ 2 / 2) = _
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, zero_mul, zero_add]
      exact congrArg Real.exp (by ring)
    simp_rw [hmgf, ← Real.exp_sum, Finset.sum_div]
  simp_rw [← haux]
  rw [← lintegral_prod _ hfm.aemeasurable, lintegral_prod_symm _ hfm.aemeasurable]
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp ((∑ i, u i ^ 2) / 4)) ∂A := by
      refine lintegral_mono fun u => ?_
      change (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, u i * X i ω)) ∂P) ≤ _
      rw [lintegral_exp_gaussian (hGaussian u) (hmean u)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hvar u]))
    _ = _ := by
      let g : ι → ℝ → ℝ := fun _ x => Real.exp (x ^ 2 / 4)
      have hprod (u : ι → ℝ) : Real.exp ((∑ i, u i ^ 2) / 4) = ∏ i, g i (u i) := by
        simp only [g, ← Real.exp_sum, Finset.sum_div]
      simp_rw [hprod]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (Integrable.fintype_prod (fun _ => halfGaussian_square.1))
        (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
        integral_fintype_prod_eq_prod g]
      simp only [g, halfGaussian_square.2, Finset.prod_const, Finset.card_univ,
        ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

end KPZ.ForecastOne
