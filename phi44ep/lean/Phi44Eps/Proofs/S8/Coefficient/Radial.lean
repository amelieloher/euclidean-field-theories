module

public import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The radial integral in the coefficient of the flow

Paper `paper/phi44eps.tex`, lines 2592–2605. By the first formula in (e.crit.Fode) the function `r^{2α} F(r²)^{-2}` has the derivative `2α F(0) r^{2α-1} e^{-r²} F(r²)^{-3}`,
and by the second one it grows from zero to one. So `∫ r^{2+ε} e^{-r²} F(r²)^{-3} dr = 1/(2αF(0))`, and the exponent `2` in place of `2 + ε` costs `O(ε)`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Coefficient

/-- The function `e^{-s} F(s)^{-3}`. -/
@[expose] noncomputable def radialShape (ε s : ℝ) : ℝ := Real.exp (-s) * (cutoffProfile ε s ^ 3)⁻¹

/-- `∫₀^∞ (r + r⁴) e^{-r²} dr`, the constant of the change of the exponent. -/
@[expose] noncomputable def radialError : ℝ := ∫ r in Ioi (0 : ℝ), (r + r ^ 4) * Real.exp (-r ^ 2)

theorem radialError_nonneg : 0 ≤ radialError :=
  setIntegral_nonneg measurableSet_Ioi fun r hr => by
    have : (0 : ℝ) < r := hr
    positivity

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

theorem profile_zero_le {s : ℝ} (hs : 0 ≤ s) : cutoffProfile ε 0 ≤ cutoffProfile ε s := Cutoff.monotone_cutoffProfile hε hε1 hs

theorem profile_pos {s : ℝ} (hs : 0 ≤ s) : 0 < cutoffProfile ε s := (Cutoff.cutoffProfile_zero_pos hε hε1).trans_le (profile_zero_le hε hε1 hs)

theorem radialShape_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radialShape ε s :=
  mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (pow_nonneg (profile_pos hε hε1 hs).le _))

theorem radialShape_le {s : ℝ} (hs : 0 ≤ s) : radialShape ε s ≤ (cutoffProfile ε 0 ^ 3)⁻¹ * Real.exp (-s) := by
  have h0 := Cutoff.cutoffProfile_zero_pos hε hε1
  rw [radialShape, mul_comm]
  gcongr
  exact profile_zero_le hε hε1 hs

theorem continuousOn_radialShape : ContinuousOn (radialShape ε) (Ici 0) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn.mul
    (((Cutoff.continuous_cutoffProfile hε hε1).pow 3).continuousOn.inv₀ fun _ hs => (pow_pos (profile_pos hε hε1 hs) 3).ne')

theorem continuous_radialShape_sq : Continuous fun r : ℝ => radialShape ε (r ^ 2) :=
  (continuousOn_radialShape hε hε1).comp_continuous (continuous_pow 2) fun r => sq_nonneg r

/-- `s^{α/2} ≤ F(s) ≤ s^{α/2} + F(0)`. -/
private theorem profile_between {s : ℝ} (hs : 0 ≤ s) :
    s ^ (alphaExp ε / 2) ≤ cutoffProfile ε s ∧ cutoffProfile ε s ≤ s ^ (alphaExp ε / 2) + cutoffProfile ε 0 := by
  have h := Cutoff.symbol_eq hε hε1 one_pos hs
  have h1 := Cutoff.cutMultiplier_nonneg hε hε1 one_pos s
  have h2 := Cutoff.cutMultiplier_le hε hε1 one_pos hs
  rw [cutMass_eq_mul_cutoffProfile] at h2
  rw [Real.one_rpow, one_mul] at h h2
  rw [one_pow, one_mul] at h
  constructor <;> linarith

omit hε hε1 in
private theorem sq_rpow {r : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (alphaExp ε / 2) = r ^ alphaExp ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  push_cast
  ring

/-- The derivative of `r^{2α} F(r²)^{-2}` (line 2598). -/
private theorem hasDerivAt_primitive {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => r ^ (2 * alphaExp ε) * (cutoffProfile ε (r ^ 2) ^ 2)⁻¹)
      (2 * alphaExp ε * cutoffProfile ε 0 * (r ^ (2 + ε) * radialShape ε (r ^ 2))) r := by
  obtain ⟨C, hC⟩ := cutoffProfileEquation
  obtain ⟨hsm, -, -, -, -, hode, -⟩ := hC ε hε hε1
  have hF := profile_pos hε hε1 (sq_nonneg r)
  have hd : HasDerivAt (cutoffProfile ε) (deriv (cutoffProfile ε) (r ^ 2)) (r ^ 2) :=
    (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 := Real.hasDerivAt_rpow_const (p := 2 * alphaExp ε) (Or.inl hr.ne')
  have h0 : HasDerivAt (fun x : ℝ => cutoffProfile ε (x ^ 2)) (deriv (cutoffProfile ε) (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1))) r :=
    HasDerivAt.comp (h₂ := cutoffProfile ε) (h := fun x => x ^ 2) r hd (hasDerivAt_pow 2 r)
  have h2 := (h0.fun_pow 2).fun_inv (pow_pos hF 2).ne'
  refine (h1.fun_mul h2).congr_deriv ?_
  have h3 : r ^ (2 * alphaExp ε) = r ^ (2 + ε) * r := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    unfold alphaExp
    ring
  have h4 : r ^ (2 * alphaExp ε - 1) = r ^ (2 + ε) := by
    congr 1
    unfold alphaExp
    ring
  have h5 := hode (r ^ 2)
  rw [h3, h4, radialShape]
  generalize r ^ (2 + ε) = X
  generalize deriv (cutoffProfile ε) (r ^ 2) = D at *
  generalize Real.exp (-r ^ 2) = E at *
  generalize cutoffProfile ε 0 = F₀ at *
  generalize cutoffProfile ε (r ^ 2) = F at *
  field_simp
  push_cast
  linear_combination (-2 * F * X) * h5

private theorem tendsto_primitive : Tendsto (fun r => r ^ (2 * alphaExp ε) * (cutoffProfile ε (r ^ 2) ^ 2)⁻¹) atTop (𝓝 1) := by
  have hα : 0 < alphaExp ε := by linarith [(Cutoff.half_alphaExp_bounds hε hε1).1]
  have h0 := Cutoff.cutoffProfile_zero_pos hε hε1
  have h1 : Tendsto (fun r => r ^ alphaExp ε * (cutoffProfile ε (r ^ 2))⁻¹) atTop (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => 1 - cutoffProfile ε 0 * r ^ (-alphaExp ε)) atTop (𝓝 1) := by
      simpa using ((tendsto_rpow_neg_atTop hα).const_mul (cutoffProfile ε 0)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      obtain ⟨h3, h4⟩ := profile_between hε hε1 (sq_nonneg r)
      rw [sq_rpow hr.le] at h3 h4
      have hp : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr _
      have hF := profile_pos hε hε1 (sq_nonneg r)
      have h5 : (cutoffProfile ε (r ^ 2))⁻¹ ≤ (r ^ alphaExp ε)⁻¹ := inv_anti₀ hp h3
      have h6 : 1 ≤ r ^ alphaExp ε * (cutoffProfile ε (r ^ 2))⁻¹ + cutoffProfile ε 0 * (cutoffProfile ε (r ^ 2))⁻¹ := by
        rw [← add_mul, ← div_eq_mul_inv, one_le_div hF]
        exact h4
      rw [Real.rpow_neg hr.le]
      linarith [mul_le_mul_of_nonneg_left h5 h0.le]
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have h3 := (profile_between hε hε1 (sq_nonneg r)).1
      rw [sq_rpow hr.le] at h3
      rw [← div_eq_mul_inv, div_le_one (profile_pos hε hε1 (sq_nonneg r))]
      exact h3
  have h7 := h1.pow 2
  rw [one_pow] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [mul_pow, inv_pow, mul_comm 2, Real.rpow_mul hr.le]
  norm_num

/-- The integral with the exponent `2α - 1 = 2 + ε` (line 2601). -/
theorem integral_radial_exact : IntegrableOn (fun r => r ^ (2 + ε) * radialShape ε (r ^ 2)) (Ioi 0) ∧
    2 * alphaExp ε * cutoffProfile ε 0 * ∫ r in Ioi (0 : ℝ), r ^ (2 + ε) * radialShape ε (r ^ 2) = 1 := by
  have hα : 0 < alphaExp ε := by linarith [(Cutoff.half_alphaExp_bounds hε hε1).1]
  have h0 := Cutoff.cutoffProfile_zero_pos hε hε1
  have hc : 0 < 2 * alphaExp ε * cutoffProfile ε 0 := by positivity
  have hcont : ContinuousWithinAt (fun r => r ^ (2 * alphaExp ε) * (cutoffProfile ε (r ^ 2) ^ 2)⁻¹) (Ici 0) 0 :=
    ((Real.continuous_rpow_const (by positivity)).mul ((((Cutoff.continuous_cutoffProfile hε hε1).comp (continuous_pow 2)).pow 2).inv₀
      fun r => (pow_pos (profile_pos hε hε1 (sq_nonneg r)) 2).ne')).continuousWithinAt
  have hd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) := hasDerivAt_primitive hε hε1 hr
  have hpos (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 ≤ 2 * alphaExp ε * cutoffProfile ε 0 * (r ^ (2 + ε) * radialShape ε (r ^ 2)) :=
    mul_nonneg hc.le (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (radialShape_nonneg hε hε1 (sq_nonneg r)))
  have ht := tendsto_primitive hε hε1
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos ht
  have he := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos ht
  rw [integral_const_mul, Real.zero_rpow (by positivity), zero_mul, sub_zero] at he
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc.ne') _).1 hi, he⟩

private theorem abs_rpow_sub_one {r : ℝ} (hr : 0 < r) : r ^ 2 * |r ^ ε - 1| ≤ ε * (r + r ^ 4) := by
  rcases le_total 1 r with h | h
  · have h1 : r ^ ε ≤ r := (Real.rpow_le_rpow_of_exponent_le h (by linarith : ε ≤ 1)).trans_eq (Real.rpow_one r)
    have h2 : 1 ≤ r ^ ε := Real.one_le_rpow h hε
    have h3 : 1 - (r ^ ε)⁻¹ ≤ ε * Real.log r := by
      have := Real.one_sub_inv_le_log_of_pos (one_pos.trans_le h2)
      rwa [Real.log_rpow hr] at this
    have h4 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have h5 : r ^ ε - 1 ≤ ε * r * r := by
      calc r ^ ε - 1 = r ^ ε * (1 - (r ^ ε)⁻¹) := by field_simp
        _ ≤ r * (ε * r) := by
          gcongr
          · exact sub_nonneg.2 (inv_le_one_of_one_le₀ h2)
          · exact h3.trans (by gcongr)
        _ = ε * r * r := by ring
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg r), mul_nonneg hε hr.le]
  · have h2 : r ^ ε ≤ 1 := Real.rpow_le_one hr.le h hε
    have h3 : 1 + ε * Real.log r ≤ r ^ ε := by
      have := Real.add_one_le_exp (Real.log r * ε)
      rw [← Real.rpow_def_of_pos hr] at this
      linarith
    have h4 : 1 - r⁻¹ ≤ Real.log r := Real.one_sub_inv_le_log_of_pos hr
    have h5 : 1 - r ^ ε ≤ ε * r⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left h4 hε]
    rw [abs_of_nonpos (by linarith), neg_sub]
    calc r ^ 2 * (1 - r ^ ε) ≤ r ^ 2 * (ε * r⁻¹) := by gcongr
      _ = ε * r := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg hε (pow_nonneg hr.le 4)]

omit hε hε1 in
private theorem integrableOn_error : IntegrableOn (fun r : ℝ => (r + r ^ 4) * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := 1) (by norm_num)
  have h4 := integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := (4 : ℕ)) (by norm_num)
  refine (h1.add h4).congr (.of_forall fun r => ?_)
  simp only [Pi.add_apply, Real.rpow_one, Real.rpow_natCast, neg_mul, one_mul]
  ring

/-- The exponent `2` in place of `2 + ε` (line 2602). -/
theorem abs_integral_radial_sub_le :
    |2 * alphaExp ε * cutoffProfile ε 0 * (∫ r in Ioi (0 : ℝ), r ^ 2 * radialShape ε (r ^ 2)) - 1| ≤
      2 * alphaExp ε * (cutoffProfile ε 0 ^ 2)⁻¹ * radialError * ε := by
  have hα : 0 < alphaExp ε := by linarith [(Cutoff.half_alphaExp_bounds hε hε1).1]
  have h0 := Cutoff.cutoffProfile_zero_pos hε hε1
  obtain ⟨hi, he⟩ := integral_radial_exact hε hε1
  have hE := (integrableOn_error).const_mul (ε * (cutoffProfile ε 0 ^ 3)⁻¹)
  have hbound (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ‖r ^ 2 * radialShape ε (r ^ 2) - r ^ (2 + ε) * radialShape ε (r ^ 2)‖ ≤
      ε * (cutoffProfile ε 0 ^ 3)⁻¹ * ((r + r ^ 4) * Real.exp (-r ^ 2)) := by
    have hr0 : 0 < r := hr
    have hp : r ^ (2 + ε) = r ^ 2 * r ^ ε := by rw [Real.rpow_add hr0, Real.rpow_two]
    have hs := radialShape_nonneg hε hε1 (sq_nonneg r)
    calc ‖r ^ 2 * radialShape ε (r ^ 2) - r ^ (2 + ε) * radialShape ε (r ^ 2)‖
        = r ^ 2 * |r ^ ε - 1| * radialShape ε (r ^ 2) := by
          rw [hp, show r ^ 2 * radialShape ε (r ^ 2) - r ^ 2 * r ^ ε * radialShape ε (r ^ 2) = -(r ^ 2 * (r ^ ε - 1) * radialShape ε (r ^ 2)) by ring,
            norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg r)]
      _ ≤ ε * (r + r ^ 4) * ((cutoffProfile ε 0 ^ 3)⁻¹ * Real.exp (-r ^ 2)) :=
          mul_le_mul (abs_rpow_sub_one hε hε1 hr0) (radialShape_le hε hε1 (sq_nonneg r)) hs (by positivity)
      _ = _ := by ring
  have hdi : IntegrableOn (fun r => r ^ 2 * radialShape ε (r ^ 2) - r ^ (2 + ε) * radialShape ε (r ^ 2)) (Ioi 0) := by
    refine hE.mono' (ContinuousOn.aestronglyMeasurable (ContinuousOn.sub ?_ ?_) measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hbound))
    · exact ((continuous_pow 2).mul (continuous_radialShape_sq hε hε1)).continuousOn
    · exact ((Real.continuous_rpow_const (by linarith)).mul (continuous_radialShape_sq hε hε1)).continuousOn
  have hi2 : IntegrableOn (fun r => r ^ 2 * radialShape ε (r ^ 2)) (Ioi 0) :=
    (hdi.add hi).congr (.of_forall fun r => by simp only [Pi.add_apply]; ring)
  have h1 := norm_integral_le_of_norm_le hE ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hbound))
  rw [integral_sub hi2 hi, integral_const_mul, Real.norm_eq_abs, ← radialError] at h1
  rw [← he, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

end

end Phi44Eps.Proofs.Coefficient
