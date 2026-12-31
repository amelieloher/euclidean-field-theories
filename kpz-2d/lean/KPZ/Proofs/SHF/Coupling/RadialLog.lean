module

public import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial Dirichlet inverse of `ρ` as a logarithmic potential (SHF paper, Lemma 5.1(i))

Source: `paper-shf/sections/05-coupling.tex:28-30` (proof of Lemma 5.1(i), `l.u`).

With `ρ̃(s) = ρ(s e₁)` the radial profile of `ρ = η * η` (`radialDensity`), the radial Dirichlet
inverse `𝒢ρ` of the disk problem (`KPZ.DiskProblem.radialInverse (potentialProfile η)`) is
`(𝒢ρ)(r) = -∫₀¹ s ρ̃(s) log max(s, r) ds` for `0 < r ≤ 1` (`logMaxPotential_eq_neg_radialInverse`).
Combined with the circle averages of the logarithm (`KPZ.SHF.Coupling.LogPotential`), this is the
statement of the paper that `𝒢ρ = -(2π)⁻¹ ρ * log|·|` on the unit disk, which gives
`∫ ρ 𝒢ρ = -I_ρ/(2π)`.
-/

open MeasureTheory Set KPZ.DiskProblem

namespace KPZ.SHF.Coupling

@[expose] public noncomputable section

/-- The radial profile `ρ̃(s) = ρ(s e₁)` of `ρ = η * η`, on the whole line (even in `s`). -/
def radialDensity (η : Mollifier) (s : ℝ) : ℝ := η.autocorr (s • diskAxis)

theorem continuous_radialDensity (η : Mollifier) : Continuous (radialDensity η) :=
  (contDiff_diskAutocorr η).continuous.comp (continuous_id.smul continuous_const)

private theorem norm_smul_axis (s : ℝ) : ‖s • diskAxis‖ = |s| := by
  rw [norm_smul, norm_diskAxis, mul_one, Real.norm_eq_abs]

/-- `ρ(x) = ρ̃(|x|)`. -/
theorem autocorr_eq_radialDensity (η : Mollifier) (x : Plane) :
    η.autocorr x = radialDensity η ‖x‖ :=
  diskAutocorr_radial η x _ (by rw [norm_smul_axis, abs_norm])

theorem radialDensity_abs (η : Mollifier) (s : ℝ) : radialDensity η |s| = radialDensity η s :=
  diskAutocorr_radial η _ _ (by rw [norm_smul_axis, norm_smul_axis, abs_abs])

theorem radialDensity_eq_zero (η : Mollifier) {s : ℝ} (hs : 1 / 4 < |s|) :
    radialDensity η s = 0 :=
  η.autocorr_eq_zero_of_lt (by rwa [norm_smul_axis])

theorem radialDensity_nonneg (η : Mollifier) (s : ℝ) : 0 ≤ radialDensity η s :=
  diskAutocorr_nonneg η _

/-- The mass `A(r) = ∫₀^r s ρ̃(s) ds` (so `∫_{B_r} ρ = 2π A(r)`). -/
def radialMass (η : Mollifier) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, s * radialDensity η s

/-- The logarithmic potential `Φ(r) = ∫₀¹ s ρ̃(s) log max(s, r) ds`. -/
def logMaxPotential (η : Mollifier) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s * radialDensity η s * Real.log (max s r)

theorem logMaxPotential_def (η : Mollifier) (r : ℝ) :
    logMaxPotential η r = ∫ s in (0 : ℝ)..1, s * radialDensity η s * Real.log (max s r) := rfl

private theorem continuous_massIntegrand (η : Mollifier) :
    Continuous (fun s : ℝ => s * radialDensity η s) :=
  continuous_id.mul (continuous_radialDensity η)

private theorem continuous_logIntegrand (η : Mollifier) :
    Continuous (fun s : ℝ => s * Real.log s * radialDensity η s) :=
  Real.continuous_mul_log.mul (continuous_radialDensity η)

/-- For `0 < r ≤ 1`, `Φ(r) = log r · A(r) + ∫_r^1 s log s ρ̃(s) ds`. -/
theorem logMaxPotential_eq (η : Mollifier) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    logMaxPotential η r =
      Real.log r * radialMass η r + ∫ s in r..1, s * Real.log s * radialDensity η s := by
  have hc : Continuous (fun s : ℝ => s * radialDensity η s * Real.log (max s r)) :=
    (continuous_massIntegrand η).mul ((continuous_id.max continuous_const).log
      fun s => (hr.trans_le (le_max_right s r)).ne')
  unfold logMaxPotential
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
    (hc.intervalIntegrable r 1)]
  congr 1
  · rw [radialMass, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.le] at hs
    simp only [max_eq_right hs.2]
    ring
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr₁] at hs
    simp only [max_eq_left hs.1]
    ring

private theorem hasDerivAt_radialMass (η : Mollifier) (x : ℝ) :
    HasDerivAt (radialMass η) (x * radialDensity η x) x :=
  ((continuous_massIntegrand η).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem hasDerivAt_logTail (η : Mollifier) (x : ℝ) :
    HasDerivAt (fun r => ∫ s in r..1, s * Real.log s * radialDensity η s)
      (-(x * Real.log x * radialDensity η x)) x := by
  have h := ((continuous_logIntegrand η).integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  exact intervalIntegral.integral_symm 1 r

/-- `r ∫₀¹ t ρ̃(rt) dt = r⁻¹ A(r)` for `0 < r ≤ 1`, in the form of the derivative of the radial
inverse. -/
private theorem radialAverage_eq (η : Mollifier) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x * (∫ t in (0 : ℝ)..1, t * potentialProfile η (projIcc 0 1 zero_le_one (x * t))) =
      x⁻¹ * radialMass η x := by
  have h₁ : (∫ t in (0 : ℝ)..1, t * potentialProfile η (projIcc 0 1 zero_le_one (x * t))) =
      ∫ t in (0 : ℝ)..1, x⁻¹ * ((x * t) * radialDensity η (x * t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hm : x * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hx.le ht.1, (mul_le_mul hx₁ ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)⟩
    simp only [projIcc_of_mem _ hm, potentialProfile_apply, radialDensity]
    field_simp
  rw [h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s => s * radialDensity η s) hx.ne', mul_zero,
    mul_one, smul_eq_mul, radialMass]
  field_simp

/-- **The Dirichlet inverse of `ρ` is minus the log-max potential**: for `0 < r ≤ 1`,
`(𝒢ρ)(r) = -∫₀¹ s ρ̃(s) log max(s, r) ds`. -/
theorem logMaxPotential_eq_neg_radialInverse (η : Mollifier) {r : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) : logMaxPotential η r = -radialInverse (potentialProfile η) r := by
  let B : ℝ → ℝ := fun r => ∫ s in r..1, s * Real.log s * radialDensity η s
  let H : ℝ → ℝ := fun x =>
    Real.log x * radialMass η x + B x + radialInverse (potentialProfile η) x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt H (x⁻¹ * radialMass η x + Real.log x * (x * radialDensity η x) +
        -(x * Real.log x * radialDensity η x) +
        -(x * ∫ t in (0 : ℝ)..1, t * potentialProfile η (projIcc 0 1 zero_le_one (x * t)))) x :=
    (((Real.hasDerivAt_log hx.ne').mul (hasDerivAt_radialMass η x)).add
      (hasDerivAt_logTail η x)).add (hasDerivAt_radialInverse_integral _ x)
  have hcont : ContinuousOn H (Icc r 1) := fun x hx =>
    (hd x (hr.trans_le hx.1)).continuousAt.continuousWithinAt
  have hzero (x : ℝ) (hx : x ∈ Ico r 1) : HasDerivWithinAt H 0 (Ici x) x := by
    have hx₀ : 0 < x := hr.trans_le hx.1
    have h := hd x hx₀
    rw [radialAverage_eq η hx₀ hx.2.le] at h
    convert h.hasDerivWithinAt using 1
    ring
  have hc := constant_of_has_deriv_right_zero hcont hzero 1 ⟨hr₁, le_rfl⟩
  have h1 : H 1 = 0 := by
    simp only [H, B, Real.log_one, zero_mul, intervalIntegral.integral_same, radialInverse_one,
      add_zero]
  rw [logMaxPotential_eq η hr hr₁]
  have hH : H r = 0 := hc.symm.trans h1
  simp only [H] at hH
  linarith only [hH]

end

end KPZ.SHF.Coupling
