module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# The kernel of `D_R` at distances of the order `R`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5398): the covariance `D_R` of the noise is at least `cR^{-3-α}` at distances of at most `2CR`, on `ℤ³` and on every torus.
-/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- **The lower bound of `D_R`.** -/
theorem exists_cutKernel_lower {a : ℝ} (ha : 0 < a) : ∃ c > (0 : ℝ), ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, R₀ ≤ R → ∀ z : Site, siteNorm z ≤ a * R →
    c * R ^ (-(3 + alphaExp ε)) ≤ cutKernel ε R z ∧ ∀ (N : ℕ) [NeZero N], c * R ^ (-(3 + alphaExp ε)) ≤ torusCutKernel N ε R (torusProj N z) := by
  obtain ⟨c, hc, C, h⟩ := heatKernelBounds.2.1 a ha
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨1 / (2 * M) * (c * (1 / 3)), by positivity, max 1 C, le_max_left _ _, fun ε hε R hR z hz => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hα : alphaExp ε ∈ Set.Icc (3 / 2 : ℝ) (8 / 5) := by rw [alphaExp]; constructor <;> linarith [hε.1, hε.2]
  have key : 1 / (2 * M) * (c * (1 / 3)) * R ^ (-(3 + alphaExp ε)) ≤ cutKernel ε R z := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith [hα.1]) hR2
    have hpow' := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2) + (-1 - alphaExp ε / 2)) (by linarith [hα.1]) hR2
    have hint : IntegrableOn (fun t : ℝ => heatKernel t z * t ^ (-1 - alphaExp ε / 2)) (Set.Ioi (R ^ 2)) := by
      refine hpow.mono' (((Kernels.continuous_heatKernel z).measurable.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hR2.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg (Kernels.heatKernel_nonneg ht0.le z) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Kernels.heatKernel_le_one ht0.le z)
    have h1 : c * (1 / 3) * R ^ (-(3 + alphaExp ε)) ≤ ∫ t in Set.Ioi (R ^ 2), heatKernel t z * t ^ (-1 - alphaExp ε / 2) := by
      have h2 : ∫ t in Set.Ioi (R ^ 2), c * t ^ (-(3 / 2) + (-1 - alphaExp ε / 2)) ≤ ∫ t in Set.Ioi (R ^ 2), heatKernel t z * t ^ (-1 - alphaExp ε / 2) := by
        refine setIntegral_mono_on (hpow'.const_mul c) hint measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := hR2.trans ht
        have ht1 : R ≤ t := by nlinarith [Set.mem_Ioi.1 ht]
        have h3 : R ≤ √t := Real.le_sqrt_of_sq_le (le_of_lt ht)
        have h4 := h t (hR1.trans ht1) (((le_max_right _ _).trans hR).trans ht1) z (hz.trans (mul_le_mul_of_nonneg_left h3 ha.le))
        rw [Real.rpow_add ht0, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht0.le _)
      refine le_trans ?_ h2
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hα.1]) hR2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have e1 : (R ^ 2) ^ (-(3 / 2) + (-1 - alphaExp ε / 2) + 1) = R ^ (-(3 + alphaExp ε)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1
        push_cast
        ring
      rw [e1, neg_div, ← div_neg, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
      rw [one_mul]
      exact inv_anti₀ (by linarith [hα.1]) (by linarith [hα.2])
    have h2 : 1 / (2 * M) ≤ subordConst ε := by
      have h3 := hΓ (1 - alphaExp ε / 2) ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have h4 : 0 < Real.Gamma (1 - alphaExp ε / 2) := hm.trans_le h3.1
      rw [subordConst, div_le_div_iff₀ (by positivity) h4]
      nlinarith [h3.2, hα.1]
    rw [cutKernel, mul_assoc]
    exact mul_le_mul h2 h1 (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / (2 * M)).trans h2)
  refine ⟨key, fun N _ => key.trans ?_⟩
  have h1 := Periodisation.hasSum_torusCutKernel N hε.1 (by linarith [hε.2]) hR0 (torusProj N z)
  have h2 := le_hasSum h1 z fun w _ => by
    split_ifs
    · exact LatticeChain.cutKernel_nonneg hε hR0 w
    · exact le_rfl
  simpa using h2

end Phi44Eps.Proofs.SpecificHeat
