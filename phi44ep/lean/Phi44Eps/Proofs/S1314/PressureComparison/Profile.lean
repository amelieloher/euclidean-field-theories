module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S1314.PressureComparison.Legendre
import Phi44Eps.Proofs.S1314.LeeYang.Main
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The pressure and the magnetisation in units of the length `R`

Paper `paper/phi44eps.tex`, lines 4687–4698 and 4722–4728. With `u = R^{(3-α)/2}` and `h = R^{-(3+α)/2} k` the function `f = pressureGain` has the derivative `m(k) = u M_R(λ,h)`, and
e.magn.cubic is the bound e.magn.fprime. The bound `m(k) ≤ χ̄_R k` holds because `m(k)/k` does not increase and has a limit at most `χ̄_R` as `k ↓ 0`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureComparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem fieldAtLength_pos (ε : ℝ) (hR : 0 < R) {k : ℝ} (hk : 0 < k) : 0 < fieldAtLength ε R k := mul_pos (Real.rpow_pos_of_pos hR _) hk

theorem fieldAtLength_nonneg (ε : ℝ) (hR : 0 < R) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fieldAtLength ε R k := mul_nonneg (Real.rpow_nonneg hR.le _) hk

/-- `R³ R^{-(3+α)/2} = R^{(3-α)/2}`. -/
theorem unit_field (ε : ℝ) (hR : 0 < R) : R ^ 3 * R ^ (-((3 + alphaExp ε) / 2)) = R ^ ((3 - alphaExp ε) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hR]
  congr 1
  push_cast
  ring

/-- `R³ d_R = R^{3-α} d₁`. -/
theorem unit_mass (ε : ℝ) (hR : 0 < R) : R ^ 3 * cutMass ε R = (R ^ ((3 - alphaExp ε) / 2)) ^ 2 * cutMass ε 1 := by
  have h : R ^ 3 * R ^ (-alphaExp ε) = (R ^ ((3 - alphaExp ε) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [cutMass, cutMass, Real.one_rpow, ← mul_div_assoc, h, mul_one_div]

/-- The function `f` and its derivative satisfy the hypotheses of `Legendre.lean`. -/
theorem gainProfile (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hX : 0 < scaledChi ε g lam R) (hG : 0 ≤ runningCoupling ε g lam R)
    {C : ℝ}
    (hcubic : ∀ k, 0 < k → 1 - scaledChi ε g lam R ^ 3 * runningCoupling ε g lam R * k ^ 2 ≤
        magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) / (cutChi ε g lam R * fieldAtLength ε R k) ∧
      magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) / (cutChi ε g lam R * fieldAtLength ε R k) ≤
        1 - scaledChi ε g lam R ^ 3 * runningCoupling ε g lam R * k ^ 2 + C * runningCoupling ε g lam R ^ 2 * k ^ 4) :
    GainProfile (pressureGain ε g lam R) (fun k => R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k)) (scaledChi ε g lam R)
      (runningCoupling ε g lam R) (C * scaledChi ε g lam R) := by
  set X := scaledChi ε g lam R with hXdef
  set G := runningCoupling ε g lam R
  set M := magnetisation ε g lam (cutKernel ε R) with hMdef
  set c := R ^ (-((3 + alphaExp ε) / 2)) with hc
  set u := R ^ ((3 - alphaExp ε) / 2) with hu
  have hc0 : 0 < c := Real.rpow_pos_of_pos hR _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hR _
  have hR' := ENNReal.ofReal_pos.2 hR
  have eD : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  obtain ⟨hp, hMc, hder⟩ := magnetisationDerivative ε hε.1 hε.2 g lam hgb _ hR'
  rw [eD] at hp hMc hder
  have hmon := uniformFieldMonotone ε hε.1 hε.2 g lam hgb _ (.inr ⟨R, hR, rfl⟩)
  have hf (k : ℝ) : fieldAtLength ε R k = c * k := rfl
  have hχ : 0 < cutChi ε g lam R := by
    rw [hXdef, scaledChi] at hX
    exact pos_of_mul_pos_right hX (Real.rpow_nonneg hR.le _)
  -- the quotient of e.magn.cubic
  have hQ (k : ℝ) (hk : 0 < k) : u * M (c * k) = X * k * (M (c * k) / (cutChi ε g lam R * (c * k))) := by
    have e : u * c = R ^ (-alphaExp ε) := by
      rw [hu, hc, ← Real.rpow_add hR]
      congr 1
      ring
    rw [hXdef, scaledChi, ← e]
    field_simp
  have hratio (k k' : ℝ) (hk : 0 < k) (hkk : k ≤ k') : M (c * k') / (cutChi ε g lam R * (c * k')) ≤ M (c * k) / (cutChi ε g lam R * (c * k)) := by
    have h1 := ((hmon (c * k) (mul_pos hc0 hk)).2.1 (c * k') (mul_le_mul_of_nonneg_left hkk hc0.le)).2
    have e (t : ℝ) : M (c * t) / (cutChi ε g lam R * (c * t)) = M (c * t) / (c * t) / cutChi ε g lam R := by rw [div_div, mul_comm (c * t)]
    rw [e, e]
    exact div_le_div_of_nonneg_right h1 hχ.le
  have hone (k : ℝ) (hk : 0 < k) : M (c * k) / (cutChi ε g lam R * (c * k)) ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ => 1 - X ^ 3 * G * t ^ 2 + C * G ^ 2 * t ^ 4) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun t : ℝ => 1 - X ^ 3 * G * t ^ 2 + C * G ^ 2 * t ^ 4 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hk] with t ht
    exact (hratio t k ht.1 ht.2).trans (hcubic t ht.1).2
  refine ⟨hX, hG, pressureGain_zero ε g lam R, ?_, fun k hk => ?_, ?_, fun k hk => ?_, fun k k' hk hkk => ?_, fun k k' hk hkk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · exact continuousOn_const.mul ((hp.comp (continuous_const.mul continuous_id).continuousOn fun k hk => mul_nonneg hc0.le hk).sub continuousOn_const)
  · have h0 : HasDerivAt (fun k => c * k) c k := by simpa only [mul_one] using (hasDerivAt_id' k).const_mul c
    refine ((((hder (c * k) (mul_pos hc0 hk)).1.comp k h0).sub_const _).const_mul (R ^ 3)).congr_deriv ?_
    have e : R ^ 3 * c = u := unit_field ε hR
    change R ^ 3 * (M (c * k) * c) = u * M (c * k)
    rw [← e]
    ring
  · exact continuousOn_const.mul (hMc.comp (continuous_const.mul continuous_id).continuousOn fun k hk => mul_pos hc0 hk)
  · exact mul_nonneg hu0.le (hmon _ (mul_pos hc0 hk)).1.le
  · exact mul_le_mul_of_nonneg_left ((hmon _ (mul_pos hc0 hk)).2.1 _ (mul_le_mul_of_nonneg_left hkk hc0.le)).1 hu0.le
  · have hk' := hk.trans_le hkk
    simp only [hf]
    rw [hQ k hk, hQ k' hk', mul_right_comm, mul_right_comm X k, mul_div_cancel_right₀ _ hk'.ne', mul_div_cancel_right₀ _ hk.ne']
    exact mul_le_mul_of_nonneg_left (hratio k k' hk hkk) hX.le
  · have h1 := mul_le_mul_of_nonneg_left (hcubic k hk).1 (mul_pos hX hk).le
    simp only [hf] at h1 ⊢
    rw [hQ k hk]
    exact le_trans (le_of_eq (by ring)) h1
  · simp only [hf]
    rw [hQ k hk]
    exact mul_le_of_le_one_right (mul_pos hX hk).le (hone k hk)
  · have h1 := mul_le_mul_of_nonneg_left (hcubic k hk).2 (mul_pos hX hk).le
    simp only [hf] at h1 ⊢
    rw [hQ k hk]
    exact h1.trans_eq (by ring)

end Phi44Eps.Proofs.PressureComparison
