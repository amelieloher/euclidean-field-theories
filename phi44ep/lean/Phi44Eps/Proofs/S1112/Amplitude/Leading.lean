module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.CutoffData.Transforms

/-!
# The leading terms of the transforms of `𝒱_{2,r}` and `𝒱_{3,r}`

Paper `paper/phi44eps.tex`, e.ampl.leading (line 4541), with errors: `FixedShapeLeading` for the test functions `cos(r ∑ qᵢ·zᵢ)`, and the scaling e.ampl.data.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

variable {C ε r : ℝ}

/-- The size of the test function `cos(r ∑ qᵢ·zᵢ)`. -/
@[expose] noncomputable def testSize {m : ℕ} (r : ℝ) (q : Fin m → Space) : ℝ := 1 + r * ∑ i, ‖q i‖

theorem one_le_testSize {m : ℕ} (hr : 0 < r) (q : Fin m → Space) : 1 ≤ testSize r q := le_add_of_nonneg_right (mul_nonneg hr.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))

private theorem isTest {m : ℕ} (hr : 0 < r) {q : Fin m → Space} (hq : ∑ i, q i = 0) :
    IsLipschitzTest (fun z : Fin m → Space => Real.cos (r * CutoffData.configPair q z) / testSize r q) ∧ ∀ z : Fin m → Space, |Real.cos (r * CutoffData.configPair q z) / testSize r q| ≤ 1 := by
  have hL := one_le_testSize hr q
  have hL0 : 0 < testSize r q := one_pos.trans_le hL
  refine ⟨⟨fun z c => by simp only [CutoffData.configPair_translate hq], fun z z' => ?_⟩, fun z => ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub, ← map_sub, CutoffData.configPair_apply, abs_mul, abs_of_pos hr]
    calc r * |∑ i, ⟪q i, (z - z') i⟫| ≤ r * ∑ i, ‖q i‖ * ‖(z - z') i‖ :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)) hr.le
      _ = ∑ i, ‖z i - z' i‖ * (r * ‖q i‖) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
      _ ≤ ∑ i, ‖z i - z' i‖ * testSize r q := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖q i‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)) hr.le
          rw [testSize]
          linarith
      _ = _ := by rw [Finset.sum_mul]
  · rw [abs_div, abs_of_pos hL0]
    exact (div_le_self (abs_nonneg _) hL).trans (Real.abs_cos_le_one _)

theorem Small.evenProfile (H : Small C ε) : IsEvenMeasure (fixedProfile ε) := by
  have h := H.flow.evenP 1 one_pos
  have h1 : fixedCutCov ε 1 = ENNReal.ofReal (fixedScaledChi ε) • fixedProfile ε := by simp [fixedCutCov]
  rw [IsEvenMeasure, h1, Measure.map_smul _ (by fun_prop)] at h
  have hc : ENNReal.ofReal (fixedScaledChi ε) ≠ 0 := (ENNReal.ofReal_pos.2 H.chi_pos).ne'
  refine Measure.ext fun s _ => ?_
  have h2 := congrArg (fun μ : Measure Space => μ s) h
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  exact (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).1 h2

theorem Small.P_eq (H : Small C ε) (hr : 0 < r) (q : Space) : measureFourier (fixedCutCov ε r) q = fixedScaledChi ε * r ^ alphaExp ε * measureFourier (fixedProfile ε) (r • q) := by
  rw [CutoffData.measureFourier_fixedCutCov H.chi_pos.le hr, measureFourier]
  simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]

private theorem integral_scaled {m : ℕ} (μ : Measure (Fin m → Space)) (r : ℝ) (q : Fin m → Space) : ∫ z, Real.cos (r * CutoffData.configPair q z) ∂μ = configFourier μ (r • q) := by
  rw [configFourier]
  simp only [CutoffData.configPair_apply, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum]

private theorem integral_scaled_div {m : ℕ} (μ : Measure (Fin m → Space)) (r : ℝ) (q : Fin m → Space) :
    ∫ z, Real.cos (r * CutoffData.configPair q z) / testSize r q ∂μ = configFourier μ (r • q) / testSize r q := by
  rw [integral_div, integral_scaled]

private theorem rpow_quartic (hr : 0 < r) : r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) = r ^ (-ε) * (r ^ alphaExp ε) ^ 4 := by
  rw [← Real.rpow_natCast (r ^ alphaExp ε), ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  unfold alphaExp
  push_cast
  ring

private theorem rpow_sextic (hr : 0 < r) : r ^ (((3 : ℕ) : ℝ) * alphaExp ε + 3 * (((3 : ℕ) : ℝ) - 1)) = (r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7 := by
  rw [← Real.rpow_natCast (r ^ alphaExp ε), ← Real.rpow_mul hr.le, ← Real.rpow_natCast (r ^ (-ε)), ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  unfold alphaExp
  push_cast
  ring

/-- One local vertex. -/
theorem Small.quartic_leading (H : Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    |configFourier (fixedCutShape ε 2 r) q - 6 * fixedCoupling ε * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i)| ≤
      fixedScaledChi ε ^ 4 * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) * (testSize r q * (C * ε ^ 2)) := by
  have hχ := H.chi_pos
  have := H.probP
  have hL0 : 0 < testSize r q := one_pos.trans_le (one_le_testSize hr q)
  have h1 := H.quartic _ (isTest hr hq).1
  rw [integral_scaled_div, integral_scaled_div, configFourier_star _ (fun _ => H.evenProfile) _ (sum_smul_zero hq r), ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0] at h1
  rw [CutoffData.configFourier_fixedCutShape hχ.le hr, rpow_quartic hr, integral_scaled]
  simp only [H.P_eq hr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : fixedScaledChi ε ^ (2 * 2) * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) * configFourier (fixedShape ε 2) (r • q) - 6 * fixedCoupling ε * r ^ (-ε) *
      (fixedScaledChi ε ^ 4 * (r ^ alphaExp ε) ^ 4 * ∏ i, measureFourier (fixedProfile ε) (r • q i)) = fixedScaledChi ε ^ 4 * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) *
      (configFourier (fixedShape ε 2) (r • q) - 6 * fixedCoupling ε * ∏ i, measureFourier (fixedProfile ε) ((r • q) i)) := by simp only [Pi.smul_apply]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (h1.trans_eq (mul_comm _ _)) (by positivity)

/-- Two local vertices. -/
theorem Small.sextic_leading (H : Small C ε) (hr : 0 < r) {q : Fin 6 → Space} (hq : ∑ i, q i = 0) :
    |configFourier (fixedCutShape ε 3 r) q - 36 * fixedCoupling ε ^ 2 * (r ^ (-ε)) ^ 2 *
        ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedCutCov ε r) (q i)) * measureFourier (fixedCutCov ε r) (∑ i ∈ B, q i)| ≤
      fixedScaledChi ε ^ 6 * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) * (testSize r q * (C * ε ^ 3)) := by
  have hχ := H.chi_pos
  have := H.probP
  have hL0 : 0 < testSize r q := one_pos.trans_le (one_le_testSize hr q)
  have h1 := H.sextic _ (isTest hr hq).1 (isTest hr hq).2
  simp only [integral_scaled_div, configFourier_pair _ H.evenProfile _ _ (sum_smul_zero hq r)] at h1
  rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0] at h1
  rw [CutoffData.configFourier_fixedCutShape hχ.le hr, rpow_sextic hr, integral_scaled]
  simp only [H.P_eq hr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e1 : ∑ B ∈ tripleSplits, fixedScaledChi ε ^ 6 * (r ^ alphaExp ε) ^ 6 * (∏ i, measureFourier (fixedProfile ε) (r • q i)) *
      (fixedScaledChi ε * r ^ alphaExp ε * measureFourier (fixedProfile ε) (r • ∑ i ∈ B, q i)) = fixedScaledChi ε ^ 7 * (r ^ alphaExp ε) ^ 7 *
      ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedProfile ε) ((r • q) i)) * measureFourier (fixedProfile ε) (∑ i ∈ B, (r • q) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    ring
  rw [e1]
  generalize ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedProfile ε) ((r • q) i)) * measureFourier (fixedProfile ε) (∑ i ∈ B, (r • q) i) = T at h1 ⊢
  have e : fixedScaledChi ε ^ (2 * 3) * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) * configFourier (fixedShape ε 3) (r • q) - 36 * fixedCoupling ε ^ 2 * (r ^ (-ε)) ^ 2 *
      (fixedScaledChi ε ^ 7 * (r ^ alphaExp ε) ^ 7 * T) = fixedScaledChi ε ^ 6 * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) *
      (configFourier (fixedShape ε 3) (r • q) - 36 * fixedScaledChi ε * fixedCoupling ε ^ 2 * T) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (mul_comm _ _)) (by positivity)

end Phi44Eps.Proofs.SmallEps
