module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! The fitted stiffness slope is uniformly positive at a tuned flow.
The precision contributes its second moment and the averaged energy
contributes a term controlled by the fourth jet. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology

/-- A common small terminal mass controls the precision error even at the
smallest torus allowed by the infrared condition. -/
public theorem tangent_precision_small {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ≤ 1 / 8 ∧
      ∀ (t N : ℝ), t ∈ Ioc 0 θ → 0 < N → 1 ≤ t * N ^ 2 →
        C * (t ^ 2 + Real.exp (-c * N)) ≤ 1 / 4 := by
  let f := fun θ : ℝ => C * (θ ^ 2 + Real.sqrt θ / c)
  have hcont : Continuous f := by unfold f; fun_prop
  have hf : f 0 < 1 / 4 := by norm_num [f]
  have hnear := hcont.continuousAt.eventually (Iio_mem_nhds hf)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_nhdsWithin_of_eventually_nhds hnear] with θ hθ hθ'
  refine ⟨hθ.le, fun t N ht hN hs => ?_⟩
  have hInv : N⁻¹ ≤ Real.sqrt θ := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (ht.1.le.trans ht.2), inv_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos hN)]
    exact hs.trans (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg N))
  have he : Real.exp (-c * N) ≤ Real.sqrt θ / c := by
    have hh : c * N ≤ Real.exp (c * N) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ = (Real.exp (c * N))⁻¹ := by rw [neg_mul, Real.exp_neg]
      _ ≤ (c * N)⁻¹ := inv_anti₀ (mul_pos hc hN) hh
      _ = N⁻¹ / c := by rw [mul_inv, div_eq_mul_inv, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right hInv hc.le
  exact (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht.1.le ht.2 2) he) hC).trans hθ'.le

/-- Quantitative lower bound for the vertical derivative of the fitted
equation. -/
public theorem tangent_fitted_slope {b m N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) {ν t d : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 8))
    (hprec : |secondMoment (refInvDerivNu b m N ν t) + 2 * ((1 + t * tau b m)⁻¹) ^ 2| ≤ 1 / 4)
    (henergy : |d + secondMoment (refInvDerivNu b m N ν t)| ≤ 1 / 4) :
    1 / 2 ≤ d := by
  have hτ := tau_mem_Icc hb m
  have hd : 0 < 1 + t * tau b m := by linarith only [mul_nonneg ht.1.le hτ.1]
  have htop : 1 + t * tau b m ≤ 5 / 4 := by
    have h := mul_le_mul ht.2 hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith only [h]
  have hq : (4 / 5 : ℝ) ≤ (1 + t * tau b m)⁻¹ := by
    exact (by norm_num : (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹).trans_le (inv_anti₀ hd htop)
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hq 2
  linarith only [(abs_le.mp hprec).2, (abs_le.mp henergy).1, hs]

end Phi44.Proofs
