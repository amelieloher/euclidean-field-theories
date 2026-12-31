module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integrating the scalar equation at the vanishing cutoff

Paper `paper/phi44eps.tex`, lines 4501–4506. A power bound on the forcing and on
 the initial value with exponent strictly larger than the growth exponent permits
 the lower endpoint of the variation of constants formula to be zero.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Bounds

public theorem scalarFormula {A F T : ℝ → ℝ} {r b p K : ℝ} (hr : 0 < r) (hbp : b < p)
    (_hK : 0 ≤ K) (hA : ContinuousOn A (Ioi 0)) (hT : ContinuousOn T (Ioi 0))
    (hder : ∀ t > 0, HasDerivAt F (t⁻¹ * (A t * F t - 1 / 2 * T t)) t)
    (hupper : ∀ t > 0, A t ≤ b)
    (hbound : ∀ t ∈ Ioc 0 r, |F t| ≤ K * t ^ p ∧ |T t| ≤ K * t ^ p) :
    let E : ℝ → ℝ := fun s => Real.exp (∫ t in s..r, A t / t)
    (∀ s ∈ Ioc 0 r, IntervalIntegrable (fun t => A t / t) volume s r ∧ E s ≤ (r / s) ^ b) ∧
    IntegrableOn (fun s => E s * T s / s) (Ioc 0 r) ∧
    F r = -(1 / 2) * ∫ s in Ioc 0 r, E s * T s / s := by
  let a : ℝ → ℝ := fun t => A t / t
  let E : ℝ → ℝ := fun s => Real.exp (∫ t in s..r, a t)
  have ha : ContinuousOn a (Ioi 0) := hA.div continuous_id.continuousOn (fun _ hx => hx.ne')
  have hui (s : ℝ) (hs : 0 < s) : uIcc s r ⊆ Ioi 0 := by
    intro x hx
    exact (lt_min hs hr).trans_le hx.1
  have hi (s : ℝ) (hs : 0 < s) : IntervalIntegrable a volume s r :=
    (ha.mono (hui s hs)).intervalIntegrable
  have hE (s : ℝ) (hs : 0 < s) : HasDerivAt E (E s * -a s) s := by
    have hh := intervalIntegral.integral_hasDerivAt_left (hi s hs) (ha.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (ha.continuousAt (Ioi_mem_nhds hs))
    exact hh.exp
  have hEpos (s : ℝ) : 0 < E s := Real.exp_pos _
  have hEbound (s : ℝ) (hs : s ∈ Ioc 0 r) : E s ≤ (r / s) ^ b := by
    have heq : ∫ t in s..r, b / t = b * Real.log (r / s) := by
      rw [show (fun t : ℝ => b / t) = fun t => b * t⁻¹ by funext t; ring, intervalIntegral.integral_const_mul, integral_inv]
      · rw [uIcc_of_le hs.2]; exact fun h => (not_lt_of_ge h.1 hs.1)
    have hbc : ContinuousOn (fun t : ℝ => b / t) (Ioi 0) :=
      continuousOn_const.div continuous_id.continuousOn (fun _ hx => hx.ne')
    have hbint : IntervalIntegrable (fun t : ℝ => b / t) volume s r :=
      (hbc.mono (hui s hs.1)).intervalIntegrable
    have h := intervalIntegral.integral_mono_on hs.2 (hi s hs.1) hbint (fun t ht => div_le_div_of_nonneg_right (hupper t (hs.1.trans_le ht.1)) (hs.1.trans_le ht.1).le)
    rw [heq] at h
    unfold E
    rw [Real.rpow_def_of_pos (div_pos hr hs.1), mul_comm]
    exact Real.exp_le_exp.mpr h
  have hp (s : ℝ) (hs : 0 < s) : (r / s) ^ b * (K * s ^ p) = (K * r ^ b) * s ^ (p - b) := by
    rw [Real.div_rpow hr.le hs.le, Real.rpow_sub hs]
    ring
  have hprod (s : ℝ) (hs : s ∈ Ioc 0 r) : |E s * F s| ≤ (K * r ^ b) * s ^ (p - b) := by
    rw [abs_mul, abs_of_pos (hEpos s)]
    calc E s * |F s| ≤ (r / s) ^ b * (K * s ^ p) := mul_le_mul (hEbound s hs) (hbound s hs).1 (abs_nonneg _) (Real.rpow_nonneg (div_nonneg hr.le hs.1.le) _)
      _ = _ := hp s hs.1
  have hdom (s : ℝ) (hs : s ∈ Ioc 0 r) : ‖E s * T s / s‖ ≤ (K * r ^ b) * s ^ (p - b - 1) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs.1, abs_mul, abs_of_pos (hEpos s)]
    calc E s * |T s| / s ≤ ((r / s) ^ b * (K * s ^ p)) / s := by
          exact div_le_div_of_nonneg_right (mul_le_mul (hEbound s hs) (hbound s hs).2 (abs_nonneg _) (Real.rpow_nonneg (div_nonneg hr.le hs.1.le) _)) hs.1.le
      _ = _ := by rw [hp s hs.1, Real.rpow_sub_one hs.1.ne']; ring
  have hdomint : IntegrableOn (fun s : ℝ => (K * r ^ b) * s ^ (p - b - 1)) (Ioc 0 r) := by
    have hh : IntervalIntegrable (fun s : ℝ => s ^ (p - b - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (hh.1.const_mul _)
  have hEc : ContinuousOn E (Ioi 0) := fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => E s * T s / s) (Ioi 0) :=
    (hEc.mul hT).div continuous_id.continuousOn (fun _ hx => hx.ne')
  have hint : IntegrableOn (fun s => E s * T s / s) (Ioc 0 r) :=
    hdomint.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hdom))
  have hlim : Tendsto (fun s => E s * F s) (𝓝[>] 0) (𝓝 0) := by
    have hzero : Tendsto (fun s : ℝ => (K * r ^ b) * s ^ (p - b)) (𝓝[>] 0) (𝓝 0) := by
      have hh := (Real.continuousAt_rpow_const 0 (p - b) (Or.inr (by linarith))).tendsto.const_mul (K * r ^ b)
      rw [Real.zero_rpow (by linarith : p - b ≠ 0), mul_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hzero
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hprod s ⟨hs.1, hs.2.le⟩
  have hder' (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt (fun s => E s * F s)
      (-(1 / 2) * (E s * T s / s)) s := by
    refine ((hE s hs.1).mul (hder s hs.1)).congr_deriv ?_
    dsimp [a]
    ring
  have hright : Tendsto (fun s => E s * F s) (𝓝[<] r) (𝓝 (F r)) := by
    have hh := ((hE r hr).mul (hder r hr)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r))
    simpa [E, Pi.mul_def] using hh
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hder'
    (show IntervalIntegrable (fun s => -(1 / 2) * (E s * T s / s)) volume 0 r from
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hint.const_mul _)) hlim hright
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr.le, sub_zero] at hFTC
  exact ⟨fun s hs => ⟨hi s hs.1, hEbound s hs⟩, hint, hFTC.symm⟩

end Phi44Eps.Proofs.Bounds
