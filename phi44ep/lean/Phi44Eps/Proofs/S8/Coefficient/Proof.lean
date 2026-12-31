module

public import Phi44Eps.Statements.S8.GaussianComparison
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S8.Coefficient.Lattice
import Phi44Eps.Proofs.S8.Coefficient.Radial
import Phi44Eps.Proofs.S8.Coefficient.Zone
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Profile.Flow
import Phi44Eps.Proofs.S8.Profile.Pointwise
import Phi44Eps.Proofs.S8.Profile.Range
import Phi44Eps.Proofs.S8.Profile.Weights
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The coefficient of the flow (Lemma 8.5)

Paper `paper/phi44eps.tex`, lines 2573–2606. The comparison with the Gaussian field at `x = 0`, `j = 3`, `k = 0` replaces `β_R` by its Gaussian value, up to `C(g_R + (R/R_*)^{-1/4})`. The Gaussian value is
`18 α F(0) (2π)⁻³ (4π ∫ r² e^{-r²} F(r²)^{-3} dr + O(R⁻²))`, and the integral is `1/(2αF(0)) + O(ε)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Coefficient

/-- The coefficient of the Gaussian field (lines 2588–2605). -/
private theorem exists_gaussian_bound : ∃ A ≥ (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ R : ℝ, 0 < R →
    |18 * alphaExp ε * (cutoffProfile ε 0 ^ 2)⁻¹ * R ^ 3 * siteConv (smoothingKernel R) (siteConvPow (fun y => cutMass ε R * gaussianCutKernel ε R y) 3) 0 -
      9 / (2 * Real.pi ^ 2)| ≤ A * (ε + (R ^ 2)⁻¹) := by
  obtain ⟨M, hM, M', hM', hb⟩ := exists_inv_profile_zero_le
  obtain ⟨C, hC, hz⟩ := exists_zone_bound
  have hE := radialError_nonneg
  refine ⟨36 * M' * C + 4 * M ^ 2 * radialError, by positivity, fun ε hε hε1 R hR => ?_⟩
  obtain ⟨h1, h2⟩ := Cutoff.half_alphaExp_bounds hε hε1
  have h0 := Cutoff.cutoffProfile_zero_pos hε hε1
  obtain ⟨h3, h4⟩ := hb ε hε hε1
  have h5 := hz ε hε hε1 R hR
  have h6 := abs_integral_radial_sub_le hε hε1
  have hα : 0 < alphaExp ε := by linarith
  have hα2 : alphaExp ε ≤ 2 := by linarith
  have hpi := Real.pi_gt_three
  rw [gaussian_value hε hε1 hR]
  rw [integral_radialShape_eq] at h5
  set I := ∫ p in brillouinZone, radialShape ε (R ^ 2 * lapSymbol p)
  set J := ∫ r in Ioi (0 : ℝ), r ^ 2 * radialShape ε (r ^ 2)
  set F := cutoffProfile ε 0
  have e : 18 * alphaExp ε * (F ^ 2)⁻¹ * R ^ 3 * ((2 * Real.pi)⁻¹ ^ 3 * (F ^ 3 * I)) - 9 / (2 * Real.pi ^ 2) =
      18 * alphaExp ε * F * (2 * Real.pi)⁻¹ ^ 3 * (R ^ 3 * I - 4 * Real.pi * J) + 9 / (2 * Real.pi ^ 2) * (2 * alphaExp ε * F * J - 1) := by
    field_simp
    ring
  have p1 : (2 * Real.pi)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have p2 : 9 / (2 * Real.pi ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have t1 : |18 * alphaExp ε * F * (2 * Real.pi)⁻¹ ^ 3 * (R ^ 3 * I - 4 * Real.pi * J)| ≤ 36 * M' * C * (R ^ 2)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 18 * 2 * M' * 1 * (C * (R ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  have t2 : |9 / (2 * Real.pi ^ 2) * (2 * alphaExp ε * F * J - 1)| ≤ 4 * M ^ 2 * radialError * ε := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h7 : (F ^ 2)⁻¹ ≤ M ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 h0).le h3 2
    calc _ ≤ 1 * (2 * 2 * M ^ 2 * radialError * ε) := by
          refine mul_le_mul p2 (h6.trans ?_) (abs_nonneg _) zero_le_one
          gcongr
      _ = _ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have q1 : 0 ≤ 36 * M' * C * ε := by positivity
  have q2 : 0 ≤ 4 * M ^ 2 * radialError * (R ^ 2)⁻¹ := by positivity
  linarith

/-- `R⁻² ≤ (R/R_*)^{-1/4}` (line 2591). -/
private theorem inv_sq_le {T R : ℝ} (hT : 1 < T) (hR : T ≤ R) : (R ^ 2)⁻¹ ≤ (R / T) ^ (-(1 / 4 : ℝ)) := by
  have hT0 : 0 < T := one_pos.trans hT
  have hR0 : 0 < R := hT0.trans_le hR
  have h1 : 1 ≤ R / T := (one_le_div hT0).2 hR
  have h2 : R / T ≤ R := div_le_self hR0.le hT.le
  rw [Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  calc (R / T) ^ (1 / 4 : ℝ) ≤ (R / T) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = (R / T) ^ 2 := Real.rpow_two _
    _ ≤ R ^ 2 := by gcongr

end Coefficient

open Coefficient

/-- **Lemma 8.5, The coefficient of the flow** (`Phi44Eps.FlowCoefficient.Stmt`, e.crit.beta, line 2573). -/
theorem flowCoefficient : Phi44Eps.FlowCoefficient.Stmt := by
  obtain ⟨M, hM, M', hM', hb⟩ := exists_inv_profile_zero_le
  obtain ⟨A, hA, hgauss⟩ := exists_gaussian_bound
  filter_upwards [profileComparisonPointwise, Comparison.eventually_range] with Cw h1 h2
  obtain ⟨C, h1⟩ := h1
  obtain ⟨Ck, Cnk, C₁, -, -, -, h2⟩ := h2
  refine ⟨36 * M ^ 2 * |C 0| + A, (h1.and h2).mono fun K _ ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩ => ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hε g hg => ?_⟩⟩
  obtain ⟨hw, h1⟩ := h1 ε h0 (hε.trans_le (min_le_left _ _)) g hg
  have hr := (h2 ε h0 (hε.trans_le (min_le_right _ _)) g hg).2
  refine ⟨hw, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans (hr.one_lt.trans_le hR)
  have hε5 : ε ≤ 1 / 5 := hr.param.2.1.trans (by norm_num)
  have hs := (couplingEquationIdentity ε g _ R hr.param hR0 (hr.finite R hR)).1
  obtain ⟨sG, sG₀, hcmp, -⟩ := h1 R hR 0 3 0 (by norm_num) le_rfl
  have hker : Summable (smoothingKernel R) := Comparison.summable_kernel R
  rw [Comparison.siteConv_sub_right (summable_siteConvPow_three sG) (summable_siteConvPow_three sG₀) hker] at hcmp
  have hG := hgauss ε h0 hε5 R hR0
  have hβ := runningBeta_eq hr.param hR0 (hr.finite R hR)
  have hT := inv_sq_le hr.one_lt hR
  have hg := hs.coupling_pos
  obtain ⟨a1, a2⟩ := Cutoff.half_alphaExp_bounds h0 hε5
  have hF := Cutoff.cutoffProfile_zero_pos h0 hε5
  have hF2 : (cutoffProfile ε 0 ^ 2)⁻¹ ≤ M ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 hF).le (hb ε h0 hε5).1 2
  set r := runningCoupling ε g (criticalMass ε g) R
  set t := (R / K.Rstar) ^ (-(1 / 4 : ℝ))
  set X := siteConv (smoothingKernel R) (siteConvPow (fun y => cutMass ε R * twoPoint (criticalCutLaw ε g R 0) y) 3) 0
  set Y := siteConv (smoothingKernel R) (siteConvPow (fun y => cutMass ε R * gaussianCutKernel ε R y) 3) 0
  have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (R ^ 2)⁻¹).trans hT
  have hc : R ^ 3 * |X - Y| ≤ |C 0| * (r + t) := by
    have e1 : R ^ (-3 : ℝ) = (R ^ 3)⁻¹ := by rw [Real.rpow_neg hR0.le]; norm_cast
    rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, e1] at hcmp
    calc R ^ 3 * |X - Y| ≤ R ^ 3 * (C 0 * (r + t) * (R ^ 3)⁻¹) := by gcongr
      _ = C 0 * (r + t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hd : |18 * alphaExp ε * (cutoffProfile ε 0 ^ 2)⁻¹ * R ^ 3 * X - 18 * alphaExp ε * (cutoffProfile ε 0 ^ 2)⁻¹ * R ^ 3 * Y| ≤
      36 * M ^ 2 * |C 0| * (r + t) := by
    have hα : 0 < alphaExp ε := by linarith
    have hα2 : alphaExp ε ≤ 2 := by linarith
    rw [← mul_sub, mul_assoc _ (R ^ 3), abs_mul, abs_mul (R ^ 3), abs_of_pos (pow_pos hR0 3), abs_of_pos (by positivity)]
    calc _ ≤ 18 * 2 * M ^ 2 * (|C 0| * (r + t)) := by gcongr
      _ = _ := by ring
  rw [hβ]
  refine (abs_sub_le _ _ _).trans ((add_le_add hd hG).trans ?_)
  have q1 : A * (ε + (R ^ 2)⁻¹) ≤ A * (ε + r + t) := mul_le_mul_of_nonneg_left (by linarith) hA
  have q2 : 36 * M ^ 2 * |C 0| * (r + t) ≤ 36 * M ^ 2 * |C 0| * (ε + r + t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end Phi44Eps.Proofs
