module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Phi44Eps.Proofs.S1112.CovarianceFlow.Scaling
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak
import Phi44Eps.Proofs.S1112.Free.Flow
import Phi44Eps.Proofs.S1112.Free.Fourier

/-!
# The limit of `𝒟_r` as `r → ∞`

Paper `paper/phi44eps.tex`, lines 4365–4371 (e.ampl.limit). The integrals of `ψ` against `𝒫_r° - 𝒫_r` tend to zero like `r^{α-2}`, by e.ampl.conv; those against `𝒫_r` tend to `𝒜(ε) ∫ψ𝒢` by e.scal.cov, and those against
`𝒢_r` tend to `∫ψ𝒢` by dominated convergence.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CovFlow

variable {ε K : ℝ}

/-- The free part: `∫ψ d𝒢_r → ∫ψ𝒢`. -/
theorem tendsto_free (h0 : 0 ≤ ε) (h1 : ε < 1) {ψ : Space → ℝ} (hψ : IsCc ψ) (hi : Integrable fun x => ψ x * rieszKernel ε x) :
    Tendsto (fun r => ∫ x, ψ x ∂freeCutCov ε r) atTop (𝓝 (∫ x, ψ x * rieszKernel ε x)) := by
  have hF := (freeCutoffFieldFlow ε h0 h1).2
  have h : Tendsto (fun r => ∫ x, freeCutDensity ε r x * ψ x) atTop (𝓝 (∫ x, ψ x * rieszKernel ε x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x * rieszKernel ε x‖) ?_ ?_ hi.norm ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (FreeField.integrable_freeCutDensity h0 h1 hr).aestronglyMeasurable.mul hψ.1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with r hr
      filter_upwards [FreeField.ae_ne_zero] with x hx
      obtain ⟨m1, m2, -⟩ := hF x hx
      have h2 := FreeField.freeCutDensity_nonneg h0 h1 hr hx
      have h3 : freeCutDensity ε r x ≤ rieszKernel ε x := by
        refine ge_of_tendsto m2 ?_
        filter_upwards [eventually_ge_atTop r] with s hs
        exact m1 hr (hr.trans_le hs) hs
      rw [norm_mul, norm_mul, mul_comm, Real.norm_of_nonneg h2, Real.norm_of_nonneg (h2.trans h3)]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    · filter_upwards [FreeField.ae_ne_zero] with x hx
      simpa only [mul_comm] using (hF x hx).2.1.mul_const (ψ x)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (FreeField.integral_freeCutCov h0 h1 hr ψ).symm

/-- The bound `∫|x-y|^{-s} dμ ≤ C` for `y ≠ 0` holds at `y = 0` too, and `μ` has no atom there. -/
private theorem close_zero {μ : Measure Space} {s : ℝ} (hs : 0 < s) {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ s)⁻¹ ∂μ ≤ B) :
    ∫⁻ x, (‖x‖ₑ ^ s)⁻¹ ∂μ ≤ B ∧ ∀ᵐ x ∂μ, x ≠ 0 := by
  have hc (x : Space) : Tendsto (fun y : Space => (‖x - y‖ₑ ^ s)⁻¹) (𝓝[≠] 0) (𝓝 (‖x‖ₑ ^ s)⁻¹) := by
    have h1 : Continuous fun y : Space => (‖x - y‖ₑ ^ s)⁻¹ := ((ENNReal.continuous_rpow_const).comp (by fun_prop : Continuous fun y : Space => ‖x - y‖ₑ)).inv
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : ∫⁻ x, (‖x‖ₑ ^ s)⁻¹ ∂μ ≤ B := by
    calc ∫⁻ x, (‖x‖ₑ ^ s)⁻¹ ∂μ = ∫⁻ x, liminf (fun y : Space => (‖x - y‖ₑ ^ s)⁻¹) (𝓝[≠] 0) ∂μ := by simp only [(hc _).liminf_eq]
      _ ≤ liminf (fun y : Space => ∫⁻ x, (‖x - y‖ₑ ^ s)⁻¹ ∂μ) (𝓝[≠] 0) := lintegral_liminf_le fun y => by fun_prop
      _ ≤ liminf (fun _ : Space => B) (𝓝[≠] 0) := liminf_le_liminf (eventually_nhdsWithin_of_forall fun y hy => h y hy)
      _ = B := liminf_const _
  refine ⟨h2, ?_⟩
  filter_upwards [ae_lt_top (by fun_prop) (h2.trans_lt hB.lt_top).ne] with x hx h3
  rw [h3, enorm_zero, ENNReal.zero_rpow_of_pos hs, ENNReal.inv_zero] at hx
  exact lt_irrefl _ hx

/-- The convolution `𝒫_1° * 𝒫_1` at small distances. -/
private theorem FlowData.exists_close (H : FlowData ε K) {C : ℝ}
    (h1 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1 ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ (alphaExp ε - 2))))
    (h2 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ (2 - alphaExp ε))⁻¹ ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∫⁻ y, (∫⁻ x, (‖y + x‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1) ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal B := by
  have hα : 0 < 2 - alphaExp ε := by have := H.lt_one; unfold alphaExp; linarith
  have := finite_variation (shiftedCov ε 1)
  obtain ⟨c1, c2⟩ := close_zero hα ENNReal.ofReal_ne_top h2
  have h3 : ∫⁻ y, (∫⁻ x, (‖y + x‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1) ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal |C| * ((shiftedCov ε 1).variation Set.univ + ENNReal.ofReal C) := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal |C| * (1 + (‖y‖ₑ ^ (2 - alphaExp ε))⁻¹) ∂(shiftedCov ε 1).variation := by
          refine lintegral_mono_ae (c2.mono fun y hy => ?_)
          have h4 := h1 (-y) (neg_ne_zero.2 hy)
          simp only [sub_neg_eq_add, norm_neg, add_comm _ y] at h4
          refine h4.trans ?_
          have h5 : 0 ≤ 1 + ‖y‖ ^ (alphaExp ε - 2) := by positivity
          refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) h5)).trans_eq ?_
          rw [ENNReal.ofReal_mul (abs_nonneg C), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ← ENNReal.rpow_neg, neg_sub, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]
      _ = ENNReal.ofReal |C| * ((shiftedCov ε 1).variation Set.univ + ∫⁻ y, (‖y‖ₑ ^ (2 - alphaExp ε))⁻¹ ∂(shiftedCov ε 1).variation) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_one]
      _ ≤ _ := by gcongr
  refine ⟨_, ENNReal.toReal_nonneg, h3.trans_eq (ENNReal.ofReal_toReal ?_).symm⟩
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)

/-- `|ψ(rx)| ≤ C_ψ r⁻² |x|⁻²`. -/
private theorem exists_dilate_le {ψ : Space → ℝ} (hψ : IsCc ψ) : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ x : Space, ‖ψ (r • x)‖ₑ ≤ ENNReal.ofReal (A * (r ^ 2)⁻¹) * (‖x‖ₑ ^ 2)⁻¹ := by
  obtain ⟨M, hM0, hM⟩ := isCc_bounded hψ
  obtain ⟨a, ha0, ha⟩ := hψ.2.isCompact.isBounded.exists_pos_norm_le
  refine ⟨M * a ^ 2, by positivity, fun r hr x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [enorm_zero, zero_pow two_ne_zero, ENNReal.inv_zero, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : ψ (r • x) = 0
  · rw [h, norm_zero]
    positivity
  have h1 := ha _ (subset_tsupport ψ h)
  rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
  refine (hM _).trans ?_
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hM0.le

/-- The integrals against `𝒫_r° - 𝒫_r` tend to zero. -/
private theorem FlowData.tendsto_shift (H : FlowData ε K) {C : ℝ}
    (h1 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1 ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ (alphaExp ε - 2))))
    (h2 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ (2 - alphaExp ε))⁻¹ ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal C) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    Tendsto (fun r => ∫ᵛ x, ψ x ∂•shiftedCov ε r - fixedScaledChi ε * r ^ alphaExp ε * ∫ z, ψ (r • z) ∂fixedProfile ε) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := H.exists_close h1 h2
  obtain ⟨A, hA0, hA⟩ := exists_dilate_le hψ
  have hα : 0 < 2 - alphaExp ε := by have := H.lt_one; unfold alphaExp; linarith
  have hlim : Tendsto (fun r : ℝ => |massShift ε 1| * (A * B) * r ^ (-(2 - alphaExp ε))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul (|massShift ε 1| * (A * B))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h3 : ‖∫ᵛ y, (∫ x, ψ (r • (y + x)) ∂fixedCutCov ε 1) ∂•shiftedCov ε 1‖ₑ ≤ ENNReal.ofReal (A * (r ^ 2)⁻¹ * B) := by
    refine (KernelNorm.enorm_integral_le _ _).trans ?_
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (A * (r ^ 2)⁻¹) * ∫⁻ x, (‖y + x‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1 ∂(shiftedCov ε 1).variation := by
          refine lintegral_mono fun y => (enorm_integral_le_lintegral_enorm _).trans ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact lintegral_mono fun x => hA r hr (y + x)
      _ = ENNReal.ofReal (A * (r ^ 2)⁻¹) * ∫⁻ y, (∫⁻ x, (‖y + x‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1) ∂(shiftedCov ε 1).variation := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (q := B) (by positivity)]
          gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : r ^ alphaExp ε * (r ^ 2)⁻¹ = r ^ (-(2 - alphaExp ε)) := by
    rw [neg_sub, Real.rpow_sub hr, Real.rpow_two, div_eq_mul_inv]
  rw [H.shifted_sub_scale hr hψ, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs (massShift ε 1), ← h4]
  calc r ^ alphaExp ε * (|massShift ε 1| * ‖∫ᵛ y, (∫ x, ψ (r • (y + x)) ∂fixedCutCov ε 1) ∂•shiftedCov ε 1‖) ≤ r ^ alphaExp ε * (|massShift ε 1| * (A * (r ^ 2)⁻¹ * B)) := by gcongr
    _ = _ := by ring

/-- **The limit** e.ampl.limit. -/
theorem FlowData.tendsto_defect (H : FlowData ε K) {C : ℝ}
    (h1 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ 2)⁻¹ ∂fixedCutCov ε 1 ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ (alphaExp ε - 2))))
    (h2 : ∀ y : Space, y ≠ 0 → ∫⁻ x, (‖x - y‖ₑ ^ (2 - alphaExp ε))⁻¹ ∂(shiftedCov ε 1).variation ≤ ENNReal.ofReal C) {ψ : Space → ℝ} (hψ : IsCc ψ)
    (hi : Integrable fun x => ψ x * rieszKernel ε x)
    (hl : Tendsto (fun ℓ : ℝ => fixedScaledChi ε * ℓ ^ alphaExp ε * ∫ z, ψ (ℓ • z) ∂fixedProfile ε) atTop (𝓝 (amplitude ε * ∫ x, ψ x * rieszKernel ε x))) :
    Tendsto (fun r => ∫ᵛ x, ψ x ∂•covDefect ε r) atTop (𝓝 ((amplitude ε - 1) * ∫ x, ψ x * rieszKernel ε x)) := by
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  have h3 := ((H.tendsto_shift h1 h2 hψ).add hl).sub (tendsto_free H.pos.le H.lt_one hψ hi)
  rw [zero_add, ← sub_one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have := FreeField.isFiniteMeasure_freeCutCov H.pos.le H.lt_one hr
  have hv (μ : SignedMeasure Space) : Integrable ψ μ.variation := vintegrable μ hψ.1.aestronglyMeasurable hM
  rw [covDefect, vintegral_sub_measure _ _ (hv _) (hv _), KernelNorm.integral_signedDiff (freeCutCov ε r) 0 (.of_bound hψ.1.aestronglyMeasurable M (.of_forall hM)) (by simp)]
  simp

end Phi44Eps.Proofs.CovFlow
