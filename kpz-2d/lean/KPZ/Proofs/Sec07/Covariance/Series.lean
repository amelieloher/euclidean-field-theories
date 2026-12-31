module

public import KPZ.Proofs.Sec07.Covariance.Planar
public import KPZ.Statements.Sec07.OrnsteinUhlenbeck
import KPZ.Proofs.Sec07.Covariance.Spectrum
import KPZ.Proofs.Sec07.Covariance.Laplace
import KPZ.Proofs.Sec07.Covariance.LowModes
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Spectral sums and integrals for the directional covariance and its right derivatives. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace KPZ.Covariance

public theorem angular_eq_grid (l : ℝ≥0∞) (m : Fin 2 → ℤ) :
    angularFrequency l m = grid (2 * Real.pi / l.toReal) m := by rw [grid, angularFrequency]

private theorem envelope5_le (x : Plane) :
    ((1 + ‖x‖) ^ 5)⁻¹ ≤ planeEnvelope x := by
  rw [planeEnvelope]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by simp) (by norm_num)

private theorem spectralMoment_envelope (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      ‖spectralWeight η ψ d k * (-heatRate k) ^ j‖ ≤ A * planeEnvelope k := by
  obtain ⟨A, hA, h⟩ := jetWeight_bound ψ j
  refine ⟨A, hA, fun k => ?_⟩
  have hc : ‖cosineTransform η (d • k) ^ 6‖ ≤ 1 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_cosineTransform_le_one η _)
  rw [spectralWeight, mul_right_comm, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans
    ((h k).trans (mul_le_mul_of_nonneg_left (envelope5_le k) hA))

private theorem spectralMoment_summable (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (j : ℕ) :
    Summable fun m => ‖spectralWeight η ψ d (angularFrequency l m) * (-heatRate (angularFrequency l m)) ^ j‖ := by
  obtain ⟨A, _, hA⟩ := spectralMoment_envelope η ψ d j
  rw [show angularFrequency l = grid (2 * Real.pi / l.toReal) from funext (angular_eq_grid l)]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hA _)
    ((grid_envelope (angularStep_pos hl hlt) (angularStep_le_eight hl hlt)).1.mul_left A)

@[expose] public def covarianceJet (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    (l : ℝ≥0∞) (j : ℕ) (s : ℝ) : ℝ :=
  (l.toReal ^ 2)⁻¹ * ∑' m,
    spectralWeight η ψ d (angularFrequency l m) * (-heatRate (angularFrequency l m)) ^ j *
      Real.exp (-heatRate (angularFrequency l m) * s)

public theorem spectralJet_summable (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Summable fun m => ‖spectralWeight η ψ d (angularFrequency l m) *
      (-heatRate (angularFrequency l m)) ^ j * Real.exp (-heatRate (angularFrequency l m) * s)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (spectralMoment_summable η ψ d hl hlt j)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (heatRate_nonneg _)) hs))

private theorem cov_eq_jet (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hlt : l < ⊤) :
    directionalCovariance η ψ d l = covarianceJet η ψ d l 0 := by
  ext s
  simp only [directionalCovariance, hlt.ne, ite_false, covarianceJet, pow_zero, mul_one, spectrum_eq]

private theorem count_laplaceMoment_eq (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    laplaceMoment Measure.count
      (fun m => (l.toReal ^ 2)⁻¹ * spectralWeight η ψ d (angularFrequency l m))
      (fun m => heatRate (angularFrequency l m)) j s = covarianceJet η ψ d l j s := by
  let k := angularFrequency l
  have hi : Integrable (fun m => ((l.toReal ^ 2)⁻¹ * spectralWeight η ψ d (k m)) *
      (-heatRate (k m)) ^ j * Real.exp (-heatRate (k m) * s)) Measure.count := by
    rw [integrable_count_iff]
    simpa only [k, mul_assoc, norm_mul, Real.norm_of_nonneg
      (inv_nonneg.mpr (sq_nonneg l.toReal))] using
      (spectralJet_summable η ψ d hl hlt j hs).mul_left (l.toReal ^ 2)⁻¹
  rw [laplaceMoment, integral_countable hi, covarianceJet, ← tsum_mul_left]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, mul_assoc, k]

private theorem count_moments (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (j : ℕ) :
    Integrable (fun m => ((l.toReal ^ 2)⁻¹ * spectralWeight η ψ d (angularFrequency l m)) *
      (-heatRate (angularFrequency l m)) ^ j) Measure.count := by
  rw [integrable_count_iff]
  simpa only [mul_assoc, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg l.toReal))]
    using (spectralMoment_summable η ψ d hl hlt j).mul_left (l.toReal ^ 2)⁻¹

public theorem covariance_contDiffOn (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ContDiffOn ℝ 3 (directionalCovariance η ψ d l) (Ici 0) := by
  refine (laplaceMoment_contDiffOn (μ := Measure.count)
    (measurable_of_countable (f := fun m => heatRate (angularFrequency l m)))
    (fun m => heatRate_nonneg (angularFrequency l m)) (count_moments η ψ d hl hlt) 3 0).congr ?_
  intro s hs
  rw [cov_eq_jet η ψ d hlt, count_laplaceMoment_eq η ψ d hl hlt 0 hs]

public theorem covariance_iteratedDeriv (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    iteratedDerivWithin j (directionalCovariance η ψ d l) (Ici 0) s =
      covarianceJet η ψ d l j s := by
  have h := laplaceMoment_iteratedDerivWithin (μ := Measure.count)
    (measurable_of_countable (f := fun m => heatRate (angularFrequency l m)))
    (fun m => heatRate_nonneg (angularFrequency l m)) (count_moments η ψ d hl hlt) j 0 hs
  rw [zero_add, count_laplaceMoment_eq η ψ d hl hlt j hs] at h
  rw [← h]
  apply iteratedDerivWithin_congr
  · intro t ht
    rw [cov_eq_jet η ψ d hlt, count_laplaceMoment_eq η ψ d hl hlt 0 ht]
  · exact hs

private theorem planar_moments (ψ : MatrixBump) (j : ℕ) :
    Integrable (fun k => ((2 * Real.pi) ^ 2)⁻¹ * planarWeight ψ k * (-heatRate k) ^ j) := by
  have hi := (planarJet_integrable ψ j (s := 0) le_rfl).const_mul (((2 * Real.pi) ^ 2)⁻¹)
  simpa only [planarJet, mul_zero, Real.exp_zero, mul_one, mul_assoc] using hi

private theorem planar_laplaceMoment_eq (ψ : MatrixBump) (j : ℕ) (s : ℝ) :
    laplaceMoment volume (fun k => ((2 * Real.pi) ^ 2)⁻¹ * planarWeight ψ k) heatRate j s =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ k, planarJet ψ j s k := by
  rw [laplaceMoment, ← integral_const_mul]
  simp only [planarJet, mul_assoc]

private theorem plane_cov_eq (η : Mollifier) (ψ : MatrixBump) :
    directionalCovariance η ψ 0 ⊤ =
      laplaceMoment volume (fun k => ((2 * Real.pi) ^ 2)⁻¹ * planarWeight ψ k) heatRate 0 := by
  ext s
  rw [planar_laplaceMoment_eq, directionalCovariance, ite_eq_left rfl]
  simp only [spectrum_eq, spectralWeight_zero, planarJet, pow_zero, mul_one]

public theorem planeCovariance_contDiffOn (η : Mollifier) (ψ : MatrixBump) :
    ContDiffOn ℝ 3 (directionalCovariance η ψ 0 ⊤) (Ici 0) := by
  rw [plane_cov_eq]
  exact laplaceMoment_contDiffOn heatRate_continuous.measurable heatRate_nonneg (planar_moments ψ) 3 0

public theorem planeCovariance_iteratedDeriv (η : Mollifier) (ψ : MatrixBump) (j : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    iteratedDerivWithin j (directionalCovariance η ψ 0 ⊤) (Ici 0) s =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ k, planarJet ψ j s k := by
  rw [plane_cov_eq, laplaceMoment_iteratedDerivWithin heatRate_continuous.measurable heatRate_nonneg
    (planar_moments ψ) j 0 hs, zero_add, planar_laplaceMoment_eq]

public theorem covariance_strictAnti (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 ≤ d)
    (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    StrictAntiOn (directionalCovariance η ψ d l) (Ici 0) := by
  let k := angularFrequency l
  let w := fun m => spectralWeight η ψ d (k m)
  let a := fun m => heatRate (k m)
  have hw (m) : 0 ≤ w m := spectralWeight_nonneg _ _ _ _
  have ha (m) : 0 ≤ a m := heatRate_nonneg _
  have hs₁ : Summable (fun m => w m * a m ^ 1 * Real.exp (-a m * 0)) := by
    refine .of_norm ?_
    simpa only [k, w, a, pow_one, norm_mul, norm_neg] using
      spectralJet_summable η ψ d hl hlt 1 (s := 0) le_rfl
  obtain ⟨b, hb, hlow⟩ := lowMode_lower
  have hmode : ∃ m, 0 < w m ∧ 0 < a m := by
    by_contra! h
    have hz (m) : w m * a m ^ 1 * Real.exp (-a m * 0) = 0 := by
      by_cases hp : 0 < w m
      · rw [pow_one, le_antisymm (h m hp) (ha m), mul_zero, zero_mul]
      · rw [le_antisymm (not_lt.mp hp) (hw m), zero_mul, zero_mul]
    have := hlow η ψ d hd hd₁ l hl hlt 0 (by constructor <;> norm_num) 1 le_rfl hs₁
    change b ≤ _ * ∑' m, w m * a m ^ 1 * Real.exp (-a m * 0) at this
    have hzsum : (∑' m, w m * a m ^ 1 * Real.exp (-a m * 0)) = 0 := by
      exact (tsum_congr hz).trans tsum_zero
    rw [hzsum, mul_zero] at this
    exact hb.not_ge this
  obtain ⟨m, hm, hm'⟩ := hmode
  intro t ht s hs hts
  simp only [cov_eq_jet η ψ d hlt, covarianceJet, pow_zero, mul_one]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (pow_pos
    (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne) _))
  have hs' (u : ℝ) (hu : 0 ≤ u) : Summable (fun m => w m * Real.exp (-a m * u)) :=
    Summable.of_norm (by simpa only [k, w, a, pow_zero, mul_one] using spectralJet_summable η ψ d hl hlt 0 hu)
  exact (hs' s hs).tsum_lt_tsum
    (fun n => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hts.le (ha n)])) (hw n))
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
      linarith only [mul_lt_mul_of_pos_left hts hm'])) hm) (hs' t ht)

public theorem covariance_lower (η : Mollifier) (ψ : MatrixBump) :
    ∃ b : ℝ, 0 < b ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      b ≤ directionalCovariance η ψ d l 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 2, b ≤ -derivWithin (directionalCovariance η ψ d l) (Ici 0) s := by
  obtain ⟨b, hb, h⟩ := lowMode_lower
  refine ⟨b, hb, fun d hd l hl hlt => ⟨?_, ?_⟩⟩
  · rw [cov_eq_jet η ψ d hlt, covarianceJet]
    simpa only [pow_zero, mul_one] using h η ψ d hd.1.le hd.2 l hl hlt 0
      (by constructor <;> norm_num) 0 (by omega)
      (Summable.of_norm (by simpa only [pow_zero, mul_one] using
        spectralJet_summable η ψ d hl hlt 0 (s := 0) le_rfl))
  · intro s hs
    rw [← iteratedDerivWithin_one, covariance_iteratedDeriv η ψ d hl hlt 1 hs.1, covarianceJet]
    have hsum : Summable (fun m => spectralWeight η ψ d (angularFrequency l m) *
      heatRate (angularFrequency l m) ^ 1 * Real.exp (-heatRate (angularFrequency l m) * s)) := by
      refine .of_norm ?_
      simpa only [pow_one, norm_mul, norm_neg] using spectralJet_summable η ψ d hl hlt 1 hs.1
    simp only [pow_one, mul_neg, neg_mul, tsum_neg, neg_neg]
    simpa only [pow_one, neg_mul] using h η ψ d hd.1.le hd.2 l hl hlt s hs 1 le_rfl hsum

end KPZ.Covariance
