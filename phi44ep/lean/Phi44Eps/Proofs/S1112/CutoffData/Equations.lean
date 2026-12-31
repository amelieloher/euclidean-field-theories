module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.CutoffData.Critical
public import Phi44Eps.Proofs.S1112.CutoffData.Transforms
import Phi44Eps.Proofs.S1112.CutoffData.Cosines
import Phi44Eps.Proofs.S1112.CutoffData.Limits
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment

/-!
# The equations of `𝒫_r` and `𝒱_{n,r}` in the cutoff

Paper `paper/phi44eps.tex`, lines 4295–4303. The derivative of e.ampl.data in `r` is an integral of `cos(r q·z)` and of its radial derivative. The stationary equations of Lemma 10.3, with this test function, give the
radial derivative. The multiples of the measure itself cancel, since `α - α y_* + ρ_* = 0`. The joins are left as they stand in the stationary equation.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CutoffData

/-- The sum over the joins in the stationary equation of `μ_{n,*}`, for the test function `cos(r q·z)`. -/
@[expose] noncomputable def joinSum (ε r : ℝ) (n : ℕ) (q : Fin (2 * n) → Space) : ℝ :=
  ∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
    ∫ z, Real.cos (r * configPair q z) ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))

variable {Cw ε lam : ℝ}

theorem mass_mul {r : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) (hr : 0 < r) : cutMass ε r * (fixedScaledChi ε * r ^ alphaExp ε) = fixedMass ε := by
  rw [fixedScaledChi_mul_rpow ε hr, mul_div_cancel₀ _ (Cutoff.cutMass_pos h0.le h1 hr).ne']

/-- The cancellation of the multiples of the measure (line 4297). -/
private theorem loop_eq {y a ρ : ℝ} (hy : 1 ≤ y) (h : a * y * (y - 1) - ρ * y = 0) : ρ = a * (y - 1) := by
  have h2 : y * (ρ - a * (y - 1)) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

/-- **The equation of the covariance** (e.ampl.flow1). -/
theorem cov_flow (H : CriticalLimits Cw ε lam) (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) (hy : 1 ≤ fixedMass ε)
    (hρ : alphaExp ε * fixedMass ε * (fixedMass ε - 1) - fixedLoop ε * fixedMass ε = 0)
    (hS : ∀ f : Space → ℝ, IsPolynomialC1 f →
      alphaExp ε * fixedMass ε * ((∫ z, f z ∂((fixedProfile ε).conv heatLaw).conv (fixedProfile ε)) - ∫ z, f z ∂fixedProfile ε) + fixedLoop ε * (∫ z, f z ∂fixedProfile ε) -
        alphaExp ε * fixedMass ε * (fixedMass ε / cutMass ε 1) ^ 2 / 2 * (∫ z, f (z 1 - z 0) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2)) -
          ∫ z, fderiv ℝ f z z ∂fixedProfile ε = 0) {r : ℝ} (hr : 0 < r) (q : Space) :
    HasDerivAt (fun r => measureFourier (fixedCutCov ε r) q)
      (r⁻¹ * (cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q ^ 2 - 1 / 2 * measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q)) r := by
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (Cutoff.cutMass_pos h0.le h1 one_pos).le
  have hd : 0 ≤ alphaExp ε * cutMass ε r := mul_nonneg (by unfold alphaExp; linarith) (Cutoff.cutMass_pos h0.le h1 hr).le
  have hmom := (H.profile (fun x => ‖x‖) continuous_norm ⟨1, 1, fun z => by rw [abs_of_nonneg (norm_nonneg _)]; linarith⟩).1
  refine ((hasDerivAt_scaled hmom (innerSL ℝ q) (fixedScaledChi ε) (alphaExp ε) hr).congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun s hs => measureFourier_fixedCutCov hχ hs q)).congr_deriv ?_
  have h2 := hS _ (isPolynomialC1_cos (innerSL ℝ q) r)
  have hconv : ∫ z, Real.cos (r * innerSL ℝ q z) ∂((fixedProfile ε).conv heatLaw).conv (fixedProfile ε) =
      (∫ z, Real.cos (r * innerSL ℝ q z) ∂fixedProfile ε) ^ 2 * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) := by
    have h3 (a : ℝ) := integral_cos_add H.profile_even (r • innerSL ℝ q) a
    have h4 := integral_cos_conv H.profile_even 0 r q
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, zero_add, Real.cos_zero, one_mul] at h3 h4 ⊢
    have hfin : IsFiniteMeasure ((fixedProfile ε).conv heatLaw) := by unfold Measure.conv; infer_instance
    rw [Measure.conv, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), integral_prod _ (integrable_cos (by fun_prop))]
    simp only [inner_add_right, mul_add, h3]
    rw [integral_mul_const, h4]
    ring
  have htr : measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q = fixedScaledChi ε ^ (2 * 2) * r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) *
      (alphaExp ε * cutMass ε r * (r ^ 3)⁻¹) * ∫ z, Real.cos (r * innerSL ℝ q (z 1 - z 0)) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2) := by
    rw [measureFourier_pairTrace]
    refine (configFourier_configTrace hd hr (m := 2) (fixedShape ε 2) (by positivity) _).trans ?_
    congr 1
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [configPair_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left, innerSL_apply_apply, inner_sub_right]
    rw [← Real.cos_neg]
    congr 1
    ring
  rw [htr, measureFourier_fixedCutCov hχ hr, cutDensityFourier]
  rw [hconv, loop_eq hy hρ] at h2
  have hpow : r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) = (r ^ alphaExp ε) ^ 2 * r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hm := mass_mul h0 h1 hr
  rw [hpow]
  change _ + _ - alphaExp ε * fixedMass ε * fixedScaledChi ε ^ 2 / 2 * _ - _ = 0 at h2
  generalize fixedScaledChi ε = χ at *
  generalize r ^ alphaExp ε = R at *
  generalize (∫ z, fderiv ℝ (fun z => Real.cos (r * innerSL ℝ q z)) z z ∂fixedProfile ε) = D at *
  generalize (∫ z, Real.cos (r * innerSL ℝ q z) ∂fixedProfile ε) = I at *
  generalize (∫ z, Real.cos (r * innerSL ℝ q (z 1 - z 0)) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2)) = T at *
  generalize Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) = e at *
  rw [← hm] at h2
  congr 1
  have hr3 : r ^ 3 * (r ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (-(χ * R)) * h2 + (1 / 2 * χ ^ 4 * R ^ 2 * alphaExp ε * cutMass ε r * T) * hr3

/-- **The equation of a cumulant** (e.ampl.flow2 and line 4391), before the joins are computed. -/
theorem shape_flow (H : CriticalLimits Cw ε lam) (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) (hy : 1 ≤ fixedMass ε)
    (hρ : alphaExp ε * fixedMass ε * (fixedMass ε - 1) - fixedLoop ε * fixedMass ε = 0) {n : ℕ} (hn : 2 ≤ n)
    (hS : ∀ f : (Fin (2 * n) → Space) → ℝ, IsPolynomialC1 f → (∀ (z : Fin (2 * n) → Space) (c : Space), f (fun i => z i + c) = f z) →
      alphaExp ε * fixedMass ε * ∑ i, ((∫ z, ∫ v, f (z + Pi.single i v) ∂(fixedProfile ε).conv heatLaw ∂fixedShape ε n) - ∫ z, f z ∂fixedShape ε n) -
        (3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * fixedLoop ε) * (∫ z, f z ∂fixedShape ε n) +
        alphaExp ε * fixedMass ε * (fixedMass ε / cutMass ε 1) / 2 *
          (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
              (∫ z, f z ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))) -
            ∫ z, f z ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1))) -
        ∫ z, fderiv ℝ f z z ∂fixedShape ε n = 0) {r : ℝ} (hr : 0 < r) (q : Fin (2 * n) → Space) (hq : ∑ i, q i = 0) :
    HasDerivAt (fun r => configFourier (fixedCutShape ε n r) q)
      (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * configFourier (fixedCutShape ε n r) q +
        fixedScaledChi ε ^ (2 * n) * r ^ (n * alphaExp ε + 3 * (n - 1)) * (alphaExp ε * fixedMass ε * fixedScaledChi ε / 2 * joinSum ε r n q) -
        1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 2 * n) (fixedCutShape ε (n + 1) r)) q)) r := by
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (Cutoff.cutMass_pos h0.le h1 one_pos).le
  have hd : 0 ≤ alphaExp ε * cutMass ε r := mul_nonneg (by unfold alphaExp; linarith) (Cutoff.cutMass_pos h0.le h1 hr).le
  have hmom := (H.shape n (by omega) (fun x => ‖x‖) continuous_norm ⟨1, 1, fun z => by rw [abs_of_nonneg (norm_nonneg _)]; linarith⟩).1
  refine ((hasDerivAt_scaled hmom (configPair q) (fixedScaledChi ε ^ (2 * n)) (n * alphaExp ε + 3 * (n - 1)) hr).congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun s hs => configFourier_fixedCutShape hχ hs n q)).congr_deriv ?_
  have h2 := hS _ (isPolynomialC1_cos (configPair q) r) fun z c => by rw [configPair_translate hq]
  have hm := mass_mul h0 h1 hr
  have htr : configFourier (configTrace (cutDensity ε r) (m := 2 * n) (fixedCutShape ε (n + 1) r)) q =
      fixedScaledChi ε ^ (2 * (n + 1)) * r ^ (((n + 1 : ℕ) : ℝ) * alphaExp ε + 3 * (((n + 1 : ℕ) : ℝ) - 1)) * (alphaExp ε * cutMass ε r * (r ^ 3)⁻¹) *
        ∫ z, Real.cos (r * configPair q z) ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1)) :=
    configFourier_configTrace hd hr (m := 2 * n) (fixedShape ε (n + 1)) (by positivity) q
  have hpow : r ^ (((n + 1 : ℕ) : ℝ) * alphaExp ε + 3 * (((n + 1 : ℕ) : ℝ) - 1)) = r ^ (n * alphaExp ε + 3 * ((n : ℝ) - 1)) * r ^ alphaExp ε * r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hlines : ∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i) =
      alphaExp ε * fixedMass ε * ∑ i, (∫ x, Real.cos (r * innerSL ℝ (q i) x) ∂fixedProfile ε) * Real.exp (-(r ^ 2 * ‖q i‖ ^ 2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [measureFourier_fixedCutCov hχ hr, cutDensityFourier, ← hm]
    ring
  simp only [integral_cos_jump H.profile_even] at h2
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, loop_eq hy hρ] at h2
  rw [htr, hpow, hlines, configFourier_fixedCutShape hχ hr, joinSum]
  change _ - _ + alphaExp ε * fixedMass ε * fixedScaledChi ε / 2 * _ - _ = 0 at h2
  have hχ2 : fixedScaledChi ε ^ (2 * (n + 1)) = fixedScaledChi ε ^ (2 * n) * fixedScaledChi ε ^ 2 := by ring
  rw [hχ2]
  push_cast at h2
  generalize fixedScaledChi ε ^ (2 * n) = X at *
  generalize r ^ (n * alphaExp ε + 3 * ((n : ℝ) - 1)) = Y at *
  generalize fixedScaledChi ε = χ at *
  generalize r ^ alphaExp ε = R at *
  generalize (∫ z, fderiv ℝ (fun z => Real.cos (r * configPair q z)) z z ∂fixedShape ε n) = D at *
  generalize (∫ z, Real.cos (r * configPair q z) ∂fixedShape ε n) = I at *
  generalize (∫ z, Real.cos (r * configPair q z) ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1))) = T at *
  generalize (∑ i, (∫ x, Real.cos (r * innerSL ℝ (q i) x) ∂fixedProfile ε) * Real.exp (-(r ^ 2 * ‖q i‖ ^ 2))) = L at *
  generalize (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
    ∫ z, Real.cos (r * configPair q z) ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))) = J at *
  congr 1
  have hr3 : r ^ 3 * (r ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (-(X * Y)) * h2 + (1 / 2 * X * Y * χ * alphaExp ε * T) * hm + (1 / 2 * X * χ ^ 2 * Y * R * alphaExp ε * cutMass ε r * T) * hr3

end Phi44Eps.Proofs.CutoffData
