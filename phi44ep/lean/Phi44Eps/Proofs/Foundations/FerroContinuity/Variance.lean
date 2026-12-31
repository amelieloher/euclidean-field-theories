module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroContinuity.DoubleWell
import Phi44Eps.Proofs.Foundations.FerroContinuity.OneSpin
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The variance of one spin diverges

Paper `paper/phi44eps.tex`, line 1117. For `K > 0` the weight `exp(as²/2 - γs⁴/4)` is at most `exp(aK) exp(-γs⁴/4)` where `s² ≤ 2K`, and its integral is at least `m exp(2aK)`, from an interval of
length one on which `s² ≥ 4K`. So the mass of `{s² ≤ 2K}` tends to zero as `a → ∞`, and the second moment is eventually at least `K`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open FerroContinuity

/-- On one site the law is that of one spin. -/
private theorem integral_ferroLaw_unit {g : ℝ≥0∞} (hg : 0 < g) (b a : ℝ) (F : ℝ → ℝ) :
    ∫ φ : Unit → ℝ, F (φ ()) ∂ferroLaw g b (fun _ _ => a) 0 = ∫ s, F s ∂oneSpin g b a := by
  have h : ∀ G : ℝ → ℝ, ∫ φ : Unit → ℝ, G (φ ()) ∂ferroRef g b Unit = ∫ s, G s ∂singleSpin g b := fun G =>
    (measurePreserving_funUnique (singleSpin g b) Unit).integral_comp' G
  have e : ∀ φ : Unit → ℝ, ferroExponent (fun _ _ => a) 0 φ = a / 2 * φ () ^ 2 := fun φ => by
    simp only [ferroExponent, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Pi.zero_apply, zero_mul, add_zero]
    ring
  refine (integral_ferroLaw hg b _ 0 fun φ => F (φ ())).trans ?_
  rw [integral_oneSpin]
  simp only [e]
  rw [h fun s => F s * Real.exp (a / 2 * s ^ 2), h fun s => Real.exp (a / 2 * s ^ 2)]

/-- The second moment of one spin with the weight `exp(-gs⁴/4 + as²/2)` tends to infinity as `a → ∞` (line 1117). -/
theorem oneSpinVarianceDiverges : Phi44Eps.OneSpinVarianceDiverges.Stmt := by
  intro g b hg ht
  have hγ : 0 < g.toReal := ENNReal.toReal_pos hg.ne' ht.ne
  simp_rw [integral_ferroLaw_unit hg b _ fun s => s ^ 2, integral_oneSpin_of_ne_top _ ht.ne]
  set γ := g.toReal with hγdef
  refine tendsto_atTop.2 fun K₀ => ?_
  set K := max K₀ 1 with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set I := ∫ s : ℝ, Real.exp (0 * s ^ 2 - γ / 4 * s ^ 4) with hI
  set R := √(4 * K) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 4 * K := Real.sq_sqrt (by positivity)
  set m := Real.exp (-(γ / 4 * (R + 1) ^ 4)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hlim : Tendsto (fun a : ℝ => m * Real.exp (K * a)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hK0)).const_mul_atTop hm0
  filter_upwards [eventually_ge_atTop 0, hlim.eventually_ge_atTop (2 * I)] with a ha hIa
  have hi : ∀ L : ℝ, Integrable fun s : ℝ => Real.exp (L * s ^ 2 - γ / 4 * s ^ 4) := fun L => integrable_exp_quartic (by positivity) L
  have hi2 : Integrable fun s : ℝ => s ^ 2 * Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) := by
    refine integrable_mul_exp_quartic (C := 1) (by fun_prop) (fun s => ?_) (by positivity) _
    rw [abs_of_nonneg (sq_nonneg s), one_mul, one_mul]
    linarith [Real.add_one_le_exp (s ^ 2)]
  set Z := ∫ s : ℝ, Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) with hZ
  have hZ0 : 0 < Z := integral_exp_pos (hi _)
  -- the total mass is at least `m exp(2aK)`
  have hZm : m * Real.exp (2 * (K * a)) ≤ Z := by
    have h1 : ∀ s ∈ Set.Icc R (R + 1), m * Real.exp (2 * (K * a)) ≤ Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) := fun s hs => by
      have h2 : 4 * K ≤ s ^ 2 := hR2 ▸ pow_le_pow_left₀ hR0 hs.1 2
      have h3 : s ^ 4 ≤ (R + 1) ^ 4 := pow_le_pow_left₀ (hR0.trans hs.1) hs.2 4
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a / 2)
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ γ / 4)
      rw [hm, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have h6 := setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne h1 (hi (a / 2)).integrableOn
    rw [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, mul_one] at h6
    exact h6.trans (setIntegral_le_integral (hi _) (ae_of_all _ fun s => (Real.exp_pos _).le))
  -- the pointwise bound
  have hpt : ∀ s : ℝ, 2 * K * Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) - 2 * K * Real.exp (K * a) * Real.exp (0 * s ^ 2 - γ / 4 * s ^ 4) ≤
      s ^ 2 * Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) := fun s => by
    have hw := Real.exp_pos (a / 2 * s ^ 2 - γ / 4 * s ^ 4)
    rcases le_total (2 * K) (s ^ 2) with hs | hs
    · have h1 := mul_le_mul_of_nonneg_right hs hw.le
      have h2 : 0 ≤ 2 * K * Real.exp (K * a) * Real.exp (0 * s ^ 2 - γ / 4 * s ^ 4) := by positivity
      linarith
    · have h1 : Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) ≤ Real.exp (K * a) * Real.exp (0 * s ^ 2 - γ / 4 * s ^ 4) := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a / 2)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K)
      have h3 : 0 ≤ s ^ 2 * Real.exp (a / 2 * s ^ 2 - γ / 4 * s ^ 4) := by positivity
      linarith
  have hN := integral_mono (((hi (a / 2)).const_mul (2 * K)).sub ((hi 0).const_mul (2 * K * Real.exp (K * a)))) hi2 hpt
  rw [integral_sub' ((hi (a / 2)).const_mul _) ((hi 0).const_mul _), integral_const_mul, integral_const_mul, ← hZ, ← hI] at hN
  -- the mass where `s² ≤ 2K` is small
  have hsmall : 2 * I * Real.exp (K * a) ≤ Z := by
    refine (mul_le_mul_of_nonneg_right hIa (Real.exp_pos _).le).trans (le_trans (le_of_eq ?_) hZm)
    rw [two_mul (K * a), Real.exp_add]
    ring
  refine (le_max_left K₀ 1).trans ?_
  rw [← hK, le_div_iff₀ hZ0]
  have h1 := mul_le_mul_of_nonneg_left hsmall hK0.le
  linarith

end Phi44Eps.Proofs
