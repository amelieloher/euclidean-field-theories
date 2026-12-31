module

public import Phi44Eps.Proofs.S1112.Amplitude.Bubble
import Phi44Eps.Proofs.S1112.Amplitude.Continuity
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Limits
import Phi44Eps.Proofs.S1112.Amplitude.Ode
import Phi44Eps.Proofs.S1112.CovarianceFlow.Equation
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The leading term of `ℛ_r`

Paper `paper/phi44eps.tex`, e.ampl.Rleading (lines 4553–4565): the integrating factors of e.ampl.R and e.ampl.D converge to quotients of transforms of the free field, and `g_*⁻² ℛ̂_r` converges to the transform of
`-18 ∑ (𝒢_r² - δ₀ ∫ 𝒢_r²)` with four outer lines.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C r s : ℝ}

/-! ### The integrating factors -/

private theorem tendsto_exp_integral {a : ℝ → ℝ → ℝ} {a₀ : ℝ → ℝ} {M : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, 0 < t → ContinuousAt (a ε) t)
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, 0 < t → |a ε t| ≤ M) (ht : ∀ t, 0 < t → Tendsto (fun ε => a ε t) (𝓝[>] 0) (𝓝 (a₀ t))) :
    Tendsto (fun ε => Real.exp (∫ t in s..r, a ε t / t)) (𝓝[>] 0) (𝓝 (Real.exp (∫ t in s..r, a₀ t / t))) := by
  refine (Real.continuous_exp.tendsto _).comp (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M / s) (hc.mono fun ε h => ?_) (hM.mono fun ε h => ?_)
    intervalIntegrable_const (.of_forall fun t h => ?_))
  · rw [uIoc_of_le hsr]
    exact (intervalIntegrable_div h hs hsr).1.aestronglyMeasurable
  · refine .of_forall fun t h1 => ?_
    rw [uIoc_of_le hsr] at h1
    have h0 : 0 < t := hs.trans h1.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h0]
    exact div_le_div₀ ((abs_nonneg _).trans (h t h0)) (h t h0) hs h1.1.le
  · rw [uIoc_of_le hsr] at h
    exact (ht t (hs.trans h.1)).div_const t

private theorem continuousAt_line (q : Space) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun t => cutDensityFourier 0 t q * freeCutFourier 0 t q) t :=
  (continuousAt_cutDensityFourier 0 q ht).mul (FreeField.hasDerivAt_freeCutFourier le_rfl zero_lt_one ht q).continuousAt

private theorem line_integrable (hs : 0 < s) (hsr : s ≤ r) (q : Space) : IntervalIntegrable (fun t => cutDensityFourier 0 t q * freeCutFourier 0 t q / t) volume s r :=
  intervalIntegrable_div (fun _ ht => continuousAt_line q ht) hs hsr

/-- The integrating factor of one line. -/
private theorem integral_line (hs : 0 < s) (hsr : s ≤ r) (q : Space) :
    ∫ t in s..r, cutDensityFourier 0 t q * freeCutFourier 0 t q / t = Real.log (freeCutFourier 0 r q) - Real.log (freeCutFourier 0 s q) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (freeCutFourier 0 t q)) (fun t ht => ?_) (line_integrable hs hsr q)
  rw [uIcc_of_le hsr] at ht
  have h0 : 0 < t := hs.trans_le ht.1
  have hF := FreeField.freeCutFourier_pos le_rfl zero_lt_one h0 q
  refine ((FreeField.hasDerivAt_freeCutFourier le_rfl zero_lt_one h0 q).log hF.ne').congr_deriv ?_
  field_simp

/-- The integrating factor of e.ampl.R. -/
theorem tendsto_exp_vertex (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hs : 0 < s) (hsr : s ≤ r) (q : Fin 4 → Space) :
    Tendsto (fun ε => Real.exp (∫ t in s..r, vertexRate ε q t / t)) (𝓝[>] 0) (𝓝 (legs r q / legs s q)) := by
  have h := tendsto_exp_integral (a := fun ε => vertexRate ε q) (a₀ := fun t => ∑ i, cutDensityFourier 0 t (q i) * freeCutFourier 0 t (q i)) (M := 16) hs hsr
    (hS.mono fun ε H t ht => H.continuousAt_rate q ht) (hS.mono fun ε H t ht => ?_) (fun t ht => tendsto_finsetSum _ fun i _ => (tendsto_cutDensityFourier ht (q i)).mul (tendsto_P hS ht (q i)))
  · refine limit_eq h ?_
    have hr : 0 < r := hs.trans_le hsr
    have p1 (i : Fin 4) := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr (q i)
    have p2 (i : Fin 4) := FreeField.freeCutFourier_pos le_rfl zero_lt_one hs (q i)
    simp only [Finset.sum_div]
    rw [intervalIntegral.integral_finsetSum fun i _ => line_integrable hs hsr (q i)]
    simp only [integral_line hs hsr, Real.exp_sum, Real.exp_sub, Real.exp_log (p1 _), Real.exp_log (p2 _), Finset.prod_div_distrib, Fin.prod_univ_four, legs]
  · have hd := H.d_pos ht
    have ha := H.alpha
    have h1 (i : Fin 4) : |cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)| ≤ 4 := by
      obtain ⟨k1, k2⟩ := H.kernel_bounds ht (q i)
      rw [abs_mul, abs_of_nonneg k1]
      refine (mul_le_mul k2 (H.abs_P_le' ht (q i)) (abs_nonneg _) (H.flow.density_nonneg ht)).trans ?_
      have e : alphaExp ε * cutMass ε t * (2 / cutMass ε t) = 2 * alphaExp ε := by field_simp
      rw [e]
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- The integrating factor of e.ampl.D. -/
theorem tendsto_exp_defect (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hs : 0 < s) (hsr : s ≤ r) (q : Space) :
    Tendsto (fun ε => Real.exp (∫ t in s..r, defectRate ε q t / t)) (𝓝[>] 0) (𝓝 (freeCutFourier 0 r q ^ 2 / freeCutFourier 0 s q ^ 2)) := by
  have h := tendsto_exp_integral (a := fun ε => defectRate ε q) (a₀ := fun t => cutDensityFourier 0 t q * (freeCutFourier 0 t q + freeCutFourier 0 t q)) (M := 8) hs hsr
    (hS.mono fun ε H t ht => ?_) (hS.mono fun ε H t ht => ?_) (fun t ht => (tendsto_cutDensityFourier ht q).mul ((tendsto_shifted hS ht q).add (tendsto_freeCutFourier ht q)))
  · refine limit_eq h ?_
    have hr : 0 < r := hs.trans_le hsr
    have p1 := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr q
    have p2 := FreeField.freeCutFourier_pos le_rfl zero_lt_one hs q
    have e (t : ℝ) : cutDensityFourier 0 t q * (freeCutFourier 0 t q + freeCutFourier 0 t q) / t = 2 * (cutDensityFourier 0 t q * freeCutFourier 0 t q / t) := by ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_line hs hsr, two_mul, Real.exp_add, Real.exp_sub, Real.exp_log p1, Real.exp_log p2, ← sq, div_pow]
  · have hF := (FreeField.hasDerivAt_freeCutFourier H.pos.le H.lt_one ht q).continuousAt
    refine (continuousAt_cutDensityFourier ε q ht).mul (ContinuousAt.add ?_ hF)
    refine ((H.flow.hasDerivAt_defect ht q).continuousAt.add hF).congr ((eventually_gt_nhds ht).mono fun u hu => ?_)
    change signedFourier (covDefect ε u) q + freeCutFourier ε u q = _
    rw [(H.flow.defect hu).2.2 q, sub_add_cancel]
  · have hd := H.d_pos ht
    have ha := H.alpha
    obtain ⟨k1, k2⟩ := H.kernel_bounds ht q
    have h2 : |signedFourier (shiftedCov ε t) q + freeCutFourier ε t q| ≤ 4 / cutMass ε t := by
      have a1 := H.abs_shifted_sub ht q
      have a2 := H.abs_P_le' ht q
      have a3 := FreeField.freeCutFourier_pos H.pos.le H.lt_one ht q
      have a4 := FreeField.freeCutFourier_le H.pos.le H.lt_one ht q
      have a5 : 8 * (C * ε) / cutMass ε t ≤ 1 / cutMass ε t := div_le_div_of_nonneg_right (by linarith [H.small]) hd.le
      have e1 : 4 / cutMass ε t = 1 / cutMass ε t + 2 / cutMass ε t + 1 / cutMass ε t := by ring
      rw [← one_div] at a4
      rw [e1, abs_le]
      constructor <;> linarith [abs_le.1 a1, abs_le.1 a2]
    rw [defectRate, abs_mul, abs_of_nonneg k1]
    refine (mul_le_mul k2 h2 (abs_nonneg _) (H.flow.density_nonneg ht)).trans ?_
    have e : alphaExp ε * cutMass ε t * (4 / cutMass ε t) = 4 * alphaExp ε := by field_simp
    rw [e]
    linarith

/-! ### The solution of e.ampl.R -/

/-- **The leading term of `ℛ̂_r`.** -/
theorem tendsto_R (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    Tendsto (fun ε => signedConfigFourier (vertexDefect ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (-18 * legs r q * (bubbleWave r (q 0 + q 1) + bubbleWave r (q 0 + q 2) + bubbleWave r (q 0 + q 3)))) := by
  have h : Tendsto (fun ε => ∫ s in Ioc 0 r, vertexKernel ε q r s / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (∫ s in Ioc 0 r, -36 * legs r q * ((bubbleRate s (q 0 + q 1) - bubbleRate s 0) / s + (bubbleRate s (q 0 + q 2) - bubbleRate s 0) / s + (bubbleRate s (q 0 + q 3) - bubbleRate s 0) / s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (∑ i, ‖q i‖) ^ 2 * (1 + r) ^ (8 : ℝ)) (hS.mono fun ε H => ?_) (hS.mono fun ε H => ?_) (integrable_const _) ?_
    · simpa only [div_eq_mul_inv] using (H.aesm_vertexKernel hq).mul_const (fixedCoupling ε ^ 2)⁻¹
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      have hg := H.coupling_pos
      have hC : 0 < C := one_pos.trans_le H.one_le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2)]
      refine (H.abs_vertexKernel_le hq hs).trans ?_
      have h1 : ε ^ 2 ≤ fixedCoupling ε ^ 2 := pow_le_pow_left₀ H.pos.le H.coupling_bounds.1 2
      calc C * ε ^ 2 * (∑ i, ‖q i‖) ^ 2 * (1 + r) ^ (8 : ℝ) = C * (∑ i, ‖q i‖) ^ 2 * (1 + r) ^ (8 : ℝ) * ε ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      have h1 := (tendsto_exp_vertex hS hs.1 hs.2 q).mul ((tendsto_S hS hs.1 hq).div_const s)
      refine limit_eq (h1.congr fun ε => ?_) ?_
      · rw [vertexKernel]
        ring
      · have := (legs_pos hs.1 q).ne'
        field_simp
  refine limit_eq (h.congr' (hS.mono fun ε H => ?_)) ?_
  · beta_reduce
    rw [integral_div, H.solve_R hr hq]
  · obtain ⟨a1, a2⟩ := integral_bubble hr (q 0 + q 1)
    obtain ⟨b1, b2⟩ := integral_bubble hr (q 0 + q 2)
    obtain ⟨c1, c2⟩ := integral_bubble hr (q 0 + q 3)
    rw [integral_const_mul, integral_add (Integrable.fun_add a1 b1) c1, integral_add a1 b1, a2, b2, c2]
    ring

end Phi44Eps.Proofs.SmallEps
