module

public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Phi44Eps.Proofs.S1112.CovarianceFlow.Trace
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The measures of the covariance equation: transforms, symmetry and masses

Paper `paper/phi44eps.tex`, lines 4261–4346. `FlowData ε K` collects, for one `ε`, what the unnumbered facts of Section 12 say about `𝒫_r`, `𝒱_{2,r}` and `𝒫_r°`. From them follow the Fourier transforms and the bounds of the
total variation of `Q_r`, `𝒢_r`, `𝒟_r` and `θ_r`.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.CovFlow

/-- The facts about the fixed point with a cutoff that enter the equation of the covariance. -/
structure FlowData (ε K : ℝ) : Prop where
  pos : 0 < ε
  lt_one : ε < 1
  one_le : 1 ≤ fixedMass ε
  finP : ∀ r, 0 < r → IsFiniteMeasure (fixedCutCov ε r)
  evenP : ∀ r, 0 < r → IsEvenMeasure (fixedCutCov ε r)
  massP : ∀ r, 0 < r → (fixedCutCov ε r).real Set.univ = fixedMass ε / cutMass ε r
  finV : ∀ r, 0 < r → IsFiniteMeasure (fixedCutShape ε 2 r)
  evenV : ∀ r, 0 < r → IsEvenMeasure (fixedCutShape ε 2 r)
  massV : ∀ r, 0 < r → (fixedCutShape ε 2 r).real Set.univ ≤ |6 * fixedCoupling ε * r ^ (-ε) * (fixedMass ε / cutMass ε r) ^ 4|
  finS : ∀ r, 0 < r → IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1))
  tvS : ∀ r, 0 < r → tv (shiftedCov ε r) ≤ K / cutMass ε r
  massS : ∀ r, 0 < r → shiftedCov ε r Set.univ = (cutMass ε r)⁻¹
  fourierS : ∀ r, 0 < r → ∀ q, 0 < 1 - massShift ε r * measureFourier (fixedCutCov ε r) q ∧
    signedFourier (shiftedCov ε r) q = measureFourier (fixedCutCov ε r) q / (1 - massShift ε r * measureFourier (fixedCutCov ε r) q)
  flow : ∀ r, 0 < r → ∀ q, HasDerivAt (fun r => measureFourier (fixedCutCov ε r) q)
    (r⁻¹ * (cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q ^ 2 - 1 / 2 * measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q)) r

/-! ### The series of the shifted covariance has no sine transform -/

private theorem sine_convPow {P : Measure Space} [IsFiniteMeasure P] (h : IsEvenMeasure P) (q : Space) (j : ℕ) :
    IsFiniteMeasure (convPow P j) ∧ ∫ x, Real.sin ⟪q, x⟫ ∂convPow P j = 0 := by
  induction j with
  | zero => exact ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac 0)), by simp [convPow]⟩
  | succ j ih =>
    have := ih.1
    have h1 : IsFiniteMeasure (convPow P (j + 1)) := inferInstanceAs (IsFiniteMeasure ((convPow P j).conv P))
    refine ⟨h1, ?_⟩
    have hc : Integrable (fun x : Space => Real.cos ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_cos_le_one _)
    have hs : Integrable (fun x : Space => Real.sin ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
    have hi : Integrable (fun x : Space => Real.sin ⟪q, x⟫) ((convPow P j).conv P) := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
    rw [convPow, integral_conv hi]
    simp only [inner_add_right, Real.sin_add]
    have e (x : Space) : ∫ y, Real.sin ⟪q, x⟫ * Real.cos ⟪q, y⟫ + Real.cos ⟪q, x⟫ * Real.sin ⟪q, y⟫ ∂P = Real.sin ⟪q, x⟫ * ∫ y, Real.cos ⟪q, y⟫ ∂P := by
      rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul, integral_sin_of_even h, mul_zero, add_zero]
    simp only [e]
    rw [integral_mul_const, ih.2, zero_mul]

private theorem sine_series {P : Measure Space} [IsFiniteMeasure P] (h : IsEvenMeasure P) (c : ℕ → ℝ≥0∞) [IsFiniteMeasure (Measure.sum fun j : ℕ => c j • convPow P (j + 1))] (q : Space) :
    ∫ x, Real.sin ⟪q, x⟫ ∂(Measure.sum fun j : ℕ => c j • convPow P (j + 1)) = 0 := by
  have hi : Integrable (fun x : Space => Real.sin ⟪q, x⟫) (Measure.sum fun j : ℕ => c j • convPow P (j + 1)) :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  rw [integral_sum_measure hi]
  simp [integral_smul_measure, (sine_convPow h q _).2]

variable {ε K r : ℝ}

theorem FlowData.sineFree_shiftedCov (H : FlowData ε K) (hr : 0 < r) : SineFree (shiftedCov ε r) := by
  have := H.finP r hr
  have hf := H.finS r hr
  have le (c : ℕ → ℝ) (hc : ∀ j, c j ≤ |massShift ε r| ^ j) : IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (c j) • convPow (fixedCutCov ε r) (j + 1)) := by
    refine isFiniteMeasure_of_le (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1)) (Measure.le_iff.2 fun s hs => ?_)
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hc j)) _
  have h1 := le (fun j => massShift ε r ^ j) fun j => (le_abs_self _).trans_eq (abs_pow _ _)
  have h2 := le (fun j => -(massShift ε r ^ j)) fun j => (neg_le_abs _).trans_eq (abs_pow _ _)
  exact sineFree_signedDiff (sine_series (H.evenP r hr) _) (sine_series (H.evenP r hr) _)

/-! ### The kernel `Q_r` -/

theorem FlowData.cutMass_pos (H : FlowData ε K) (hr : 0 < r) : 0 < cutMass ε r := FreeField.cutMass_pos H.lt_one hr

theorem FlowData.alpha_pos (H : FlowData ε K) : 0 < alphaExp ε := by have := H.pos; unfold alphaExp; linarith

theorem FlowData.density_nonneg (H : FlowData ε K) (hr : 0 < r) : 0 ≤ alphaExp ε * cutMass ε r := (mul_pos H.alpha_pos (H.cutMass_pos hr)).le

/-- The measure `Q_r`: it is finite, without sine transform, and its transform is `α d_r e^{-r²|q|²}`. -/
theorem FlowData.kernel (H : FlowData ε K) (hr : 0 < r) : SineFree (signedDiff (cutDensityMeasure ε r) 0) ∧ tv (signedDiff (cutDensityMeasure ε r) 0) ≤ alphaExp ε * cutMass ε r ∧
    ∀ q, signedFourier (signedDiff (cutDensityMeasure ε r) 0) q = cutDensityFourier ε r q := by
  have h0 := cutDensity_nonneg (H.density_nonneg hr)
  have hr2 : 0 < r ^ 2 := by positivity
  have e (x : Space) : cutDensity ε r x = alphaExp ε * cutMass ε r * FreeField.heat (r ^ 2) x := rfl
  have hi : Integrable (cutDensity ε r) := (FreeField.integrable_heat hr2).const_mul _
  have hint (f : Space → ℝ) : ∫ x, f x ∂cutDensityMeasure ε r = ∫ x, cutDensity ε r x * f x := by
    rw [cutDensityMeasure, integral_withDensity_eq_integral_toReal_smul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  have hfin : IsFiniteMeasure (cutDensityMeasure ε r) := isFiniteMeasure_withDensity_ofReal hi.2
  have hF (q : Space) : measureFourier (cutDensityMeasure ε r) q = cutDensityFourier ε r q := by
    rw [measureFourier, hint]
    simp only [e, mul_assoc (alphaExp ε * cutMass ε r)]
    rw [integral_const_mul, FreeField.integral_heat_cos hr2, cutDensityFourier]
  refine ⟨sineFree_signedDiff (fun q => ?_) fun q => by simp, ?_, fun q => ?_⟩
  · rw [hint]
    have h := integral_neg_eq_self (fun x : Space => cutDensity ε r x * Real.sin ⟪q, x⟫) volume
    have hn (x : Space) : cutDensity ε r (-x) = cutDensity ε r x := by simp only [cutDensity, spaceHeatKernel, norm_neg]
    simp only [hn, inner_neg_right, Real.sin_neg, mul_neg, integral_neg] at h
    linarith
  · refine (tv_signedDiff_le _ _).trans_eq ?_
    have h := hF 0
    simp only [measureFourier, inner_zero_left, Real.cos_zero, integral_const, smul_eq_mul, mul_one, cutDensityFourier, norm_zero] at h
    rw [h]
    simp
  · rw [fourier_signedDiff, hF]
    simp [measureFourier]

/-! ### The free covariance `𝒢_r` and the difference `𝒟_r` -/

theorem FlowData.free (H : FlowData ε K) (hr : 0 < r) : SineFree (signedDiff (freeCutCov ε r) 0) ∧ tv (signedDiff (freeCutCov ε r) 0) ≤ 1 / cutMass ε r ∧
    ∀ q, signedFourier (signedDiff (freeCutCov ε r) 0) q = freeCutFourier ε r q := by
  have hfin := FreeField.isFiniteMeasure_freeCutCov H.pos.le H.lt_one hr
  have hd := H.cutMass_pos hr
  refine ⟨sineFree_signedDiff (fun q => ?_) fun q => by simp, ?_, fun q => ?_⟩
  · rw [FreeField.integral_freeCutCov H.pos.le H.lt_one hr]
    have h := integral_neg_eq_self (fun x : Space => freeCutDensity ε r x * Real.sin ⟪q, x⟫) volume
    have hn (x : Space) : freeCutDensity ε r (-x) = freeCutDensity ε r x := by simp only [freeCutDensity, inner_neg_right, Real.cos_neg]
    simp only [hn, inner_neg_right, Real.sin_neg, mul_neg, integral_neg] at h
    linarith
  · refine (tv_signedDiff_le _ _).trans_eq ?_
    rw [measureReal_def, FreeField.freeCutCov_univ H.pos.le H.lt_one hr, ENNReal.toReal_ofReal (by positivity)]
    simp
  · rw [fourier_signedDiff, FreeField.measureFourier_freeCutCov H.pos.le H.lt_one hr]
    simp [measureFourier]

theorem FlowData.defect (H : FlowData ε K) (hr : 0 < r) : SineFree (covDefect ε r) ∧ tv (covDefect ε r) ≤ K / cutMass ε r + 1 / cutMass ε r ∧
    ∀ q, signedFourier (covDefect ε r) q = signedFourier (shiftedCov ε r) q - freeCutFourier ε r q := by
  obtain ⟨g1, g2, g3⟩ := H.free hr
  exact ⟨(H.sineFree_shiftedCov hr).sub g1, (tv_sub_le _ _).trans (add_le_add (H.tvS r hr) g2), fun q => by rw [covDefect, fourier_sub, g3]⟩

/-! ### The forcing `θ_r` -/

/-- The number `κ c` such that `tr_r(6g_* r^{-ε} 𝒫_r^{⊗4}) = κ c 𝒫_r * 𝒫_r`. -/
noncomputable def traceFactor (ε r : ℝ) : ℝ :=
  (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε))).toReal * ∫ p : Space × Space, cutDensity ε r (p.1 - p.2) ∂(fixedCutCov ε r).prod (fixedCutCov ε r)

/-- The bound of the total variation of `tr_r ℛ_r`. -/
@[expose] noncomputable def traceBound (ε r : ℝ) : ℝ := cutDensity ε r 0 * (2 * |6 * fixedCoupling ε * r ^ (-ε) * (fixedMass ε / cutMass ε r) ^ 4|)

theorem FlowData.trace (H : FlowData ε K) (hr : 0 < r) : SineFree (signedPairTrace ε r (vertexDefect ε r)) ∧ tv (signedPairTrace ε r (vertexDefect ε r)) ≤ traceBound ε r ∧
    ∀ q, signedFourier (signedPairTrace ε r (vertexDefect ε r)) q =
      measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q - traceFactor ε r * measureFourier (fixedCutCov ε r) q ^ 2 := by
  have := H.finP r hr
  have : IsFiniteMeasure (fixedCutShape ε 2 r : Measure (Fin 4 → Space)) := H.finV r hr
  have hd := H.density_nonneg hr
  refine ⟨sineFree_trace_defect hd (H.evenV r hr) (H.evenP r hr) ENNReal.ofReal_ne_top, ?_, fourier_trace_defect hd _ (H.evenP r hr) ENNReal.ofReal_ne_top⟩
  refine (tv_trace_defect_le hd _ _ ENNReal.ofReal_ne_top).trans (mul_le_mul_of_nonneg_left ?_ (cutDensity_nonneg hd 0))
  have h1 := H.massV r hr
  have hy : 0 ≤ fixedMass ε / cutMass ε r := div_nonneg (zero_le_one.trans H.one_le) (H.cutMass_pos hr).le
  have h2 : (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε))).toReal ≤ |6 * fixedCoupling ε * r ^ (-ε)| := by
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hy 4)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hy 4)] at h1 ⊢
  rw [H.massP r hr, two_mul]
  exact add_le_add h1 h3

end Phi44Eps.Proofs.CovFlow
