module

public import SigmaModel.Proofs.Spin.Source.ChartBudget
public import SigmaModel.Proofs.Spin.Source.PointPerturbation
public import SigmaModel.Proofs.Spin.Source.ActionCovariance

/-!
# Assembly of the free-law and tilted-law source estimates
L3483–L3500. The free coefficient comparison is combined with the
connected insertions and the replacement of the pole harmonic.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- Enlarge the common constant in a scalar readout estimate. -/
theorem ScalarReadoutBudget.mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f df u du T dT : Ω → ℝ} {g M C D : ℝ} {r : ℕ}
    (B : ScalarReadoutBudget μ f df u du T dT g M C r)
    (hC : C ≤ D) (hg : 0 ≤ g) (_hM : 0 ≤ M) :
    ScalarReadoutBudget μ f df u du T dT g M D r := by
  have H (k : ℕ) : C * g ^ k * M ^ 4 ≤ D * g ^ k * M ^ 4 := by gcongr
  exact ⟨B.fInt, B.dfInt, B.uInt, B.duInt, B.TInt, B.dTInt,
    B.fMoment.trans (H r), B.dfMoment.trans (H r),
    B.fHigher.trans (H (r + 1)), B.dfHigher.trans (H (r + 1)),
    B.fBase.trans (H (r + 2)), B.dfBase.trans (H (r + 2))⟩

/-- Bound a scalar integral error by its first absolute moment. -/
theorem scalar_integral_difference {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f T : Ω → ℝ) (hf : Integrable f μ) (hT : Integrable T μ) :
    |(∫ z, f z ∂μ) - ∫ z, T z ∂μ| ≤ ∫ z, |f z - T z| ∂μ := by
  rw [← integral_sub hf hT, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- The scalar base errors after the variance correction. -/
theorem scalar_base_errors {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSingletonClass Ω'] (μ : Measure Ω) (w : Ω')
    (f df u du T dT : Ω → ℝ) (f' df' u' du' T' dT' : Ω' → ℝ)
    (g M C κ H : ℝ) (r : ℕ) (hM : 1 ≤ M) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hκ : |κ| ≤ C)
    (B : ScalarReadoutBudget μ f df u du T dT g M C r)
    (B' : ScalarReadoutBudget (Measure.dirac w) f' df' u' du' T' dT' g M C r)
    (hbase : |(∫ z, T z ∂μ) - T' w + κ * g ^ 2 * H| ≤ C * g ^ (r + 2) * M ^ 4)
    (hder : |(∫ z, dT z ∂μ) - dT' w| ≤ C * g ^ (r + 2) * M ^ 4) :
    let a := 1 - κ * g ^ 2
    |(∫ z, f z ∂μ) - (a * (f' w + H) - H)| ≤ (3 * C + C ^ 2) * g ^ (r + 2) * M ^ 6 ∧
    |(∫ z, df z ∂μ) - a * df' w| ≤ (3 * C + C ^ 2) * g ^ (r + 2) * M ^ 6 := by
  intro a
  have hb := (scalar_integral_difference μ f T B.fInt B.TInt).trans B.fBase
  have hd := (scalar_integral_difference μ df dT B.dfInt B.dTInt).trans B.dfBase
  have hbf := B'.fBase
  have hbd := B'.dfBase
  have hfm := B'.fMoment
  have hdm := B'.dfMoment
  simp only [integral_dirac] at hbf hbd hfm hdm
  have hmul (x : ℝ) (hx : |x| ≤ C * g ^ r * M ^ 4) :
      |κ * g ^ 2 * x| ≤ C ^ 2 * g ^ (r + 2) * M ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hg 2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hκ (pow_nonneg hg 2)) hx
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  have hL (x : ℝ) : |x| ≤ (3 * C + C ^ 2) * g ^ (r + 2) * M ^ 4 →
      |x| ≤ (3 * C + C ^ 2) * g ^ (r + 2) * M ^ 6 := fun hx =>
    hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide)) (by positivity))
  constructor
  · apply hL
    have he : (∫ z, f z ∂μ) - (a * (f' w + H) - H) =
        ((∫ z, f z ∂μ) - ∫ z, T z ∂μ) +
        ((∫ z, T z ∂μ) - T' w + κ * g ^ 2 * H) +
        (T' w - f' w) + κ * g ^ 2 * f' w := by dsimp only [a]; ring
    rw [he]
    have hbf' : |T' w - f' w| ≤ C * g ^ (r + 2) * M ^ 4 := by rwa [abs_sub_comm]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hbase)) hbf'))
      (hmul _ hfm)).trans_eq (by ring))
  · apply hL
    have he : (∫ z, df z ∂μ) - a * df' w =
        ((∫ z, df z ∂μ) - ∫ z, dT z ∂μ) +
        ((∫ z, dT z ∂μ) - dT' w) +
        (dT' w - df' w) + κ * g ^ 2 * df' w := by dsimp only [a]; ring
    rw [he]
    have hbd' : |dT' w - df' w| ≤ C * g ^ (r + 2) * M ^ 4 := by rwa [abs_sub_comm]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hder)) hbd'))
      (hmul _ hdm)).trans_eq (by ring))

/-- A bounded measurable score can be inserted into every integrable test. -/
theorem integrable_scalar_score {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (s f : Ω → ℝ) (hs : Measurable s) (hf : Integrable f μ) (g : ℝ)
    (hb : ∀ z, |s z| ≤ g) : Integrable (fun z => s z • f z) μ := by
  refine (hf.norm.const_mul g).mono' (hs.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact ae_of_all μ fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- The data suffice for the tilted mean and derivative, with the uniform sixth power. -/
theorem scalar_source_of_readout {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W s f df u du T dT : Ω → ℝ)
    (g M C : ℝ) (r : ℕ) (hg : 0 ≤ g) (hg' : g ≤ 1) (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hW : Measurable W) (hs : Measurable s) (hWb : ∀ z, |W z| ≤ g) (hsb : ∀ z, |s z| ≤ g)
    (B : ScalarReadoutBudget μ f df u du T dT g M C r)
    (t dt : ℝ)
    (hbase : |(∫ z, f z ∂μ) - t| ≤ C * g ^ (r + 2) * M ^ 6)
    (hder : |(∫ z, df z ∂μ) - dt| ≤ C * g ^ (r + 2) * M ^ 6)
    (hcov : |scalarCov μ W u| ≤ C * g ^ (r + 2) * M ^ 6)
    (hcovd : |scalarCov μ W du| ≤ C * g ^ (r + 2) * M ^ 6)
    (hcovs : |scalarCov μ s u| ≤ C * g ^ (r + 2) * M ^ 6) :
    let ν := μ.tilted (fun z => -W z)
    |(∫ z, f z ∂ν) - t| ≤ 22 * C * g ^ (r + 2) * M ^ 6 ∧
    |((∫ z, df z ∂ν) - ((∫ z, s z * f z ∂ν) -
      (∫ z, s z ∂ν) * (∫ z, f z ∂ν))) - dt| ≤ 485 * C * g ^ (r + 2) * M ^ 6 := by
  have hi : Integrable s μ :=
    (integrable_const g).mono' hs.aestronglyMeasurable (ae_of_all _ fun z => hsb z)
  have hpower (d : ℕ) : C * g ^ d * M ^ 4 ≤ C * g ^ d * M ^ 6 := by gcongr; decide
  have Hb : SourceMeanBudget μ W s f df u du t dt g M C r := by
    refine ⟨B.fInt, B.dfInt, B.uInt, B.duInt, hi,
      integrable_scalar_score μ s f hs B.fInt g hsb,
      integrable_scalar_score μ s u hs B.uInt g hsb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using B.fMoment.trans (hpower r)
    · simpa only [Real.norm_eq_abs] using B.dfMoment.trans (hpower r)
    · simpa only [Real.norm_eq_abs] using B.fHigher.trans (hpower (r + 1))
    · simpa only [Real.norm_eq_abs, abs_sub_comm] using B.dfHigher.trans (hpower (r + 1))
    · simpa only [Real.norm_eq_abs] using hbase
    · simpa only [Real.norm_eq_abs] using hder
    · simpa only [Real.norm_eq_abs, scalarCov, smul_eq_mul] using hcov
    · simpa only [Real.norm_eq_abs, scalarCov, smul_eq_mul] using hcovd
    · simpa only [Real.norm_eq_abs, scalarCov, smul_eq_mul] using hcovs
  have H := source_mean_of_budget μ W s hW f df u du t dt r hg hg' hWb hsb Hb
  simpa only [Real.norm_eq_abs, smul_eq_mul] using H

end SigmaModel.SpinSource
