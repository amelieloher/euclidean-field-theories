module

public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Sums of kernels over the lattice

For the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3215–3222): "a sum of the heat kernel over `N_i^{-1}ℤ³` replaces its integral". The sum of the heat kernel of `ℝ³` at the time `t²` over a translate of `ℤ³` is at most `1 + η` for
large `t` (`exists_tsum_heat_le`), and `∑_z e^{-s|y-z|} ≤ C s⁻³` for `0 < s ≤ 1` (`exists_tsum_exp_le`). The upper bounds come from a comparison with the integral over the unit cube around each site.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

/-- A sum over the sites is at most the integral of a function that is larger on the cubes. -/
theorem tsum_le_lintegral {f : Site → ℝ≥0∞} {g : Space → ℝ≥0∞} (h : ∀ z w, ‖w - siteToSpace z‖ ≤ 1 → f z ≤ g w) : ∑' z, f z ≤ ∫⁻ w, g w := by
  have hc (z : Site) {w : Space} (hw : w ∈ LocalLimit.cell 1 z) : ‖w - siteToSpace z‖ ≤ 1 := by
    simpa [scaledSite] using LocalLimit.norm_mem_cell one_pos hw
  calc _ = ∑' z, ∫⁻ _ in LocalLimit.cell 1 z, f z := tsum_congr fun z => by rw [setLIntegral_const, LocalLimit.volume_cell one_pos]; simp
    _ ≤ ∑' z, ∫⁻ w in LocalLimit.cell 1 z, g w := ENNReal.tsum_le_tsum fun z => setLIntegral_mono' (LocalLimit.measurableSet_cell 1 z) fun w hw => h z w (hc z hw)
    _ = ∫⁻ w in ⋃ z, LocalLimit.cell 1 z, g w := (lintegral_iUnion (LocalLimit.measurableSet_cell 1) (LocalLimit.disjoint_cell one_pos) g).symm
    _ = _ := by rw [LocalLimit.iUnion_cell one_pos, setLIntegral_univ]

/-! ### Exponentials -/

private theorem integrable_exp_neg_norm : Integrable fun w : Space => Real.exp (-‖w‖) := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  refine (h4.const_mul (24 * Real.exp 1)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
  have h1 : 0 < 1 + ‖p‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 := Real.pow_div_factorial_le_exp (1 + ‖p‖) h1.le 4
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 : (1 + ‖p‖) ^ (4 : ℝ) = (1 + ‖p‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖p‖) 4
  rw [h5]
  calc _ ≤ Real.exp (-‖p‖) * (Real.exp (1 + ‖p‖) * (Nat.factorial 4 : ℕ)) := by gcongr
    _ = (Real.exp (-‖p‖) * Real.exp (1 + ‖p‖)) * (Nat.factorial 4 : ℕ) := by ring
    _ = _ := by rw [← Real.exp_add, show -‖p‖ + (1 + ‖p‖) = 1 by ring]; norm_num [Nat.factorial]; ring

theorem exists_tsum_exp_le : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ y : Space, ∑' z : Site, ENNReal.ofReal (Real.exp (-(s * ‖y - siteToSpace z‖))) ≤ ENNReal.ofReal (C * (s ^ 3)⁻¹) := by
  have hI : 0 ≤ ∫ w : Space, Real.exp (-‖w‖) := integral_nonneg fun w => (Real.exp_pos _).le
  refine ⟨Real.exp 1 * (∫ w : Space, Real.exp (-‖w‖)) + 1, by positivity, fun s hs hs1 y => ?_⟩
  have h1 : ∑' z : Site, ENNReal.ofReal (Real.exp (-(s * ‖y - siteToSpace z‖))) ≤ ∫⁻ w, ENNReal.ofReal (Real.exp 1 * Real.exp (-‖s • (y - w)‖)) := by
    refine tsum_le_lintegral fun z w hw => ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add, norm_smul, Real.norm_of_nonneg hs.le]
    refine Real.exp_le_exp.2 ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub y (siteToSpace z) w
    rw [norm_sub_rev (siteToSpace z) w] at h2
    nlinarith
  refine h1.trans ?_
  have h2 : ∫⁻ w, ENNReal.ofReal (Real.exp 1 * Real.exp (-‖s • (y - w)‖)) = ∫⁻ w : Space, ENNReal.ofReal (Real.exp 1 * Real.exp (-‖s • w‖)) :=
    lintegral_sub_left_eq_self (fun w : Space => ENNReal.ofReal (Real.exp 1 * Real.exp (-‖s • w‖))) y
  have h3 : Integrable fun w : Space => Real.exp 1 * Real.exp (-‖s • w‖) := (integrable_exp_neg_norm.comp_smul hs.ne').const_mul _
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun w => by positivity), integral_const_mul,
    Measure.integral_comp_smul volume (fun w : Space => Real.exp (-‖w‖)) s]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : |(s ^ Module.finrank ℝ Space)⁻¹| = (s ^ 3)⁻¹ := by rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  rw [h4, smul_eq_mul]
  have h5 : 0 < (s ^ 3)⁻¹ := by positivity
  nlinarith

/-! ### The heat kernel of `ℝ³` -/

private theorem heat_le {t : ℝ} (ht : 0 < t) {y z w : Space} (h : ‖w - z‖ ≤ 1) :
    spaceHeatKernel t (y - z) ≤ (4 * Real.pi * t ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (1 / (4 * t)) * Real.exp (-(1 / (4 * t * (t + 1))) * ‖y - w‖ ^ 2) := by
  rw [spaceHeatKernel, mul_assoc (_ ^ _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  set d := ‖y - z‖
  have h1 : ‖y - w‖ ≤ d + 1 := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub y z w
    rw [norm_sub_rev z w] at h2
    linarith
  have h2 : ‖y - w‖ ^ 2 ≤ (1 + 1 / t) * d ^ 2 + (1 + t) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    have h3 : (1 + 1 / t) * d ^ 2 + (1 + t) - (d + 1) ^ 2 = (d - t) ^ 2 / t := by field_simp; ring
    have h4 : 0 ≤ (d - t) ^ 2 / t := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (4 * t * (t + 1)) by positivity)
  have h4 : 1 / (4 * t * (t + 1)) * ((1 + 1 / t) * d ^ 2 + (1 + t)) = d ^ 2 / (4 * t ^ 2) + 1 / (4 * t) := by field_simp; ring
  rw [h4] at h3
  linarith

theorem tsum_heat_le {t : ℝ} (ht : 0 < t) (y : Space) :
    ∑' z : Site, ENNReal.ofReal (spaceHeatKernel t (y - siteToSpace z)) ≤ ENNReal.ofReal (Real.exp (1 / (4 * t)) * (1 + 1 / t) ^ (3 / 2 : ℝ)) := by
  set A := (4 * Real.pi * t ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (1 / (4 * t)) with hA
  set b := 1 / (4 * t * (t + 1)) with hb
  have hb0 : 0 < b := by positivity
  have hg : ∫ w : Space, Real.exp (-b * ‖w‖ ^ 2) = (Real.pi / b) ^ (3 / 2 : ℝ) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) hb0
    rw [finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hi : Integrable fun w : Space => Real.exp (-b * ‖w‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at hg
    have : 0 < (Real.pi / b) ^ (3 / 2 : ℝ) := by positivity
    linarith
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (A * Real.exp (-b * ‖y - w‖ ^ 2)) := tsum_le_lintegral fun z w hw => ENNReal.ofReal_le_ofReal (heat_le ht hw)
    _ = ∫⁻ w : Space, ENNReal.ofReal (A * Real.exp (-b * ‖w‖ ^ 2)) := lintegral_sub_left_eq_self (fun w : Space => ENNReal.ofReal (A * Real.exp (-b * ‖w‖ ^ 2))) y
    _ = ENNReal.ofReal (A * (Real.pi / b) ^ (3 / 2 : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul A) (.of_forall fun w => by positivity), integral_const_mul, hg]
    _ = _ := by
        congr 1
        have h1 : Real.pi / b = 4 * Real.pi * t ^ 2 * (1 + 1 / t) := by rw [hb]; field_simp
        rw [h1, Real.mul_rpow (by positivity) (by positivity), hA, Real.rpow_neg (by positivity)]
        have : (4 * Real.pi * t ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
        field_simp

theorem exists_tsum_heat_le {η : ℝ} (hη : 0 < η) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ y : Space, ∑' z : Site, ENNReal.ofReal (spaceHeatKernel t (y - siteToSpace z)) ≤ ENNReal.ofReal (1 + η) := by
  have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h2 : Tendsto (fun t : ℝ => Real.exp (1 / 4 * (1 / t)) * (1 + 1 / t) ^ (3 / 2 : ℝ)) atTop (𝓝 (Real.exp (1 / 4 * 0) * (1 + 0) ^ (3 / 2 : ℝ))) :=
    ((Real.continuous_exp.tendsto _).comp (h1.const_mul (1 / 4))).mul ((h1.const_add 1).rpow_const (Or.inl (by norm_num)))
  rw [mul_zero, Real.exp_zero, add_zero, Real.one_rpow, one_mul] at h2
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.1 h2).2 (1 + η) (by linarith))
  refine ⟨max T 1, le_max_right _ _, fun t ht y => (tsum_heat_le (one_pos.trans_le ((le_max_right _ _).trans ht)) y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 := hT t ((le_max_left _ _).trans ht)
  rw [show 1 / (4 * t) = 1 / 4 * (1 / t) by rw [one_div_mul_one_div]]
  exact h3.le

/-! ### Small exponents -/

/-- `e^{cs} ≤ 1 + (c/c₁) e^{c₁s}`, since the exponential is convex. -/
theorem exp_le_one_add {c c₁ s : ℝ} (hc : 0 ≤ c) (hc₁ : 0 < c₁) (h : c ≤ c₁) : Real.exp (c * s) ≤ 1 + c / c₁ * Real.exp (c₁ * s) := by
  have h0 : c / c₁ ≤ 1 := (div_le_one hc₁).2 h
  have h1 := convexOn_exp.2 (mem_univ (c₁ * s)) (mem_univ 0) (div_nonneg hc hc₁.le) (sub_nonneg.2 h0) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
  rw [← mul_assoc, div_mul_cancel₀ _ hc₁.ne'] at h1
  have := div_nonneg hc hc₁.le
  linarith

/-- The sum with a small exponent is close to the sum without it. -/
theorem tsum_exp_small {ι : Type*} {f : ι → ℝ≥0∞} {s : ι → ℝ} {c c₁ A B : ℝ} (hc : 0 ≤ c) (hc₁ : 0 < c₁) (h : c ≤ c₁) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∑' i, f i ≤ ENNReal.ofReal A)
    (hB : ∑' i, f i * ENNReal.ofReal (Real.exp (c₁ * s i)) ≤ ENNReal.ofReal B) : ∑' i, f i * ENNReal.ofReal (Real.exp (c * s i)) ≤ ENNReal.ofReal (A + c / c₁ * B) := by
  have h0 := div_nonneg hc hc₁.le
  calc _ ≤ ∑' i, (f i + ENNReal.ofReal (c / c₁) * (f i * ENNReal.ofReal (Real.exp (c₁ * s i)))) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_one_add hc hc₁ h)) _).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul h0]
        ring
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_add hA0 (by positivity), ENNReal.ofReal_mul h0]
        gcongr

end Phi44Eps.Proofs.BackPath
