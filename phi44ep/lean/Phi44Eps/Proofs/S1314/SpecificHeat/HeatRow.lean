module

public import Phi44Eps.Defs.Core.Running
public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Proofs.S1314.SpecificHeat.Kernels
import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S9.LinearLoss.MixedRows
import Phi44Eps.Proofs.S8.Mass.Kernels

/-!
# The kernel `w_R` in units of `R`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5388): "The function `q_R` is a sum of unit tests at the length `R` with coefficients that decay faster than any power." Here `R^{(3-α)/2} w_R = u^R` with a function `u ∈ C²(ℝ³)` whose
derivatives of order at most two are at most `C e^{-|z|}`. It is a heat kernel row of Section 9 at the length `R/√2`.
-/

public section

namespace Phi44Eps.Proofs.SpecificHeat

/-- `αd_u = αd_1 u^{-α}`, with `d_1` bounded from below. -/
private theorem exists_flow_mass : ∃ c > (0 : ℝ), ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ u : ℝ, 0 < u → c * u ^ (-alphaExp ε) ≤ alphaExp ε * cutMass ε u := by
  obtain ⟨c, hc, C, h⟩ := InsertionMass.exists_cutMass_bounds le_rfl
  refine ⟨c, hc, fun ε hε u hu => ?_⟩
  have h1 := (h ε hε).1
  have h2 : cutMass ε u = u ^ (-alphaExp ε) * cutMass ε 1 := by simp only [cutMass, Real.one_rpow]; ring
  have h3 : 1 ≤ alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have h4 : 0 ≤ u ^ (-alphaExp ε) := Real.rpow_nonneg hu.le _
  rw [h2]
  calc c * u ^ (-alphaExp ε) ≤ cutMass ε 1 * u ^ (-alphaExp ε) := mul_le_mul_of_nonneg_right h1 h4
    _ ≤ alphaExp ε * (cutMass ε 1 * u ^ (-alphaExp ε)) := le_mul_of_one_le_left (mul_nonneg (hc.le.trans h1) h4) h3
    _ = _ := by ring

/-- **The kernel `w_R` is a smooth function in units of `R`.** -/
theorem exists_halfKernel_profile : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 2 ≤ R → ∃ u : Space → ℝ, ContDiff ℝ 2 u ∧ unitSource ε R u = halfKernel R ∧
    ∀ z, KernelNorm.HasJet (C * R ^ (-((3 - alphaExp ε) / 2)) * Real.exp (-‖z‖)) u z := by
  obtain ⟨C, hC, H⟩ := LinearLoss.exists_heatRow_extension
  obtain ⟨c, hc, hmass⟩ := exists_flow_mass
  refine ⟨c⁻¹ * C * 2 * 4, by positivity, fun ε hε R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs2 : 0 < √(2 : ℝ) := by positivity
  have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs1 : 1 ≤ √(2 : ℝ) := by rw [Real.one_le_sqrt]; norm_num
  have hs3 : √(2 : ℝ) ≤ 2 := by nlinarith
  set r := R / √2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hs2]; linarith
  obtain ⟨u₀, hu₀, hrow, hjet⟩ := H ε hε r hr1 [] (Nat.zero_le _) 0
  set s := (3 + alphaExp ε) / 2 with hs
  set κ := alphaExp ε * cutMass ε r with hκ
  have hκ1 := hmass ε hε r hr0
  have hrα : 0 < r ^ (-alphaExp ε) := Real.rpow_pos_of_pos hr0 _
  have hκ0 : 0 < κ := (mul_pos hc hrα).trans_le hκ1
  have hRr : R = √2 * r := by rw [hr]; field_simp
  refine ⟨(κ⁻¹ * (R ^ s * r ^ (-s))) • fun z => u₀ ((-√2) • z), contDiff_const.smul (hu₀.comp (contDiff_id.const_smul _)), ?_, fun z k hk => ?_⟩
  · funext y
    have h1 := congrFun hrow (-y)
    simp only [unitSource, iteratedLatticeDiff, List.foldr_nil, sub_neg_eq_add, zero_add] at h1
    have h2 : (-√2) • scaledSite R y = scaledSite r (-y) := by
      have h3 : siteToSpace (-y) = -siteToSpace y := by ext k; simp [siteToSpace]
      rw [scaledSite, scaledSite, h3, smul_neg, smul_smul, ← neg_smul]
      congr 1
      rw [hRr]
      field_simp
    simp only [unitSource, Pi.smul_apply, smul_eq_mul]
    rw [h2]
    have h4 : R ^ (-s) * R ^ s = 1 := by rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
    have h5 : flowKernel ε r y = κ * halfKernel R y := by
      rw [flowKernel, smoothingKernel, halfKernel]
      congr 2
      rw [hRr, mul_pow, hsq]
      ring
    rw [h5] at h1
    calc _ = R ^ (-s) * R ^ s * κ⁻¹ * (r ^ (-s) * u₀ (scaledSite r (-y))) := by ring
      _ = _ := by rw [h4, h1, one_mul, inv_mul_cancel_left₀ hκ0.ne']
  · have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    have h1 := hjet ((-√2) • z) k hk
    have hz : scaledSite r 0 - (-√2) • z = √2 • z := by
      have h0 : siteToSpace 0 = 0 := by ext k; simp [siteToSpace]
      rw [scaledSite, h0, smul_zero, zero_sub, neg_smul, neg_neg]
    rw [hz, norm_smul, Real.norm_of_nonneg hs2.le, List.length_nil, pow_zero, mul_one] at h1
    have hu₁ : ContDiff ℝ 2 fun z : Space => u₀ ((-√2) • z) := hu₀.comp (contDiff_id.const_smul _)
    rw [iteratedFDeriv_const_smul_apply (hu₁.of_le hk').contDiffAt, iteratedFDeriv_comp_const_smul (-√2) (hu₀.of_le hk'), norm_smul, norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg hs2.le]
    have h2 : √(2 : ℝ) ^ k ≤ 2 := (pow_le_pow_right₀ hs1 hk).trans hsq.le
    have h3 : 0 ≤ κ⁻¹ * (R ^ s * r ^ (-s)) := by positivity
    rw [Real.norm_of_nonneg h3]
    have h4 : Real.exp (-(√2 * ‖z‖)) ≤ Real.exp (-‖z‖) := Real.exp_le_exp.2 (by nlinarith [norm_nonneg z])
    have h5 : κ⁻¹ ≤ c⁻¹ * r ^ alphaExp ε := by
      rw [← neg_neg (alphaExp ε), Real.rpow_neg hr0.le, ← mul_inv]
      exact inv_anti₀ (mul_pos hc hrα) hκ1
    have h6 : r ^ alphaExp ε * (r ^ (-s) * r ^ (-s)) = r ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      rw [hs]
      ring
    have h7 : r ^ (-3 : ℝ) ≤ 4 * R ^ (-3 : ℝ) := by
      rw [hr, Real.div_rpow hR0.le hs2.le, div_eq_mul_inv, ← Real.rpow_neg hs2.le, neg_neg, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have h8 : R ^ s * R ^ (-3 : ℝ) = R ^ (-((3 - alphaExp ε) / 2)) := by
      rw [← Real.rpow_add hR0]
      congr 1
      rw [hs]
      ring
    have hRs : 0 ≤ R ^ s := Real.rpow_nonneg hR0.le _
    have hrs : 0 ≤ r ^ (-s) := Real.rpow_nonneg hr0.le _
    calc _ ≤ c⁻¹ * r ^ alphaExp ε * (R ^ s * r ^ (-s)) * (2 * (C * r ^ (-s) * Real.exp (-‖z‖))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h5 (mul_nonneg hRs hrs)) (mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) zero_le_two) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = c⁻¹ * C * 2 * (R ^ s * (r ^ alphaExp ε * (r ^ (-s) * r ^ (-s)))) * Real.exp (-‖z‖) := by ring
      _ ≤ c⁻¹ * C * 2 * (R ^ s * (4 * R ^ (-3 : ℝ))) * Real.exp (-‖z‖) := by rw [h6]; gcongr
      _ = _ := by rw [← h8]; ring

end Phi44Eps.Proofs.SpecificHeat
