module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! Smooth bounded radial tests approximating a norm superlevel indicator. -/

open Filter
open scoped ContDiff Topology

namespace Phi44.Proofs

private noncomputable def transition (n : ℕ) (t q : ℝ) :=
  Real.smoothTransition ((n + 1 : ℝ) * (q - t ^ 2))

private noncomputable def epsilon (n : ℕ) := ((n + 1 : ℝ))⁻¹

/-- The factor multiplying a vector of squared norm q in the radial test. -/
@[expose] public noncomputable def hsWb_radial (n : ℕ) (t q : ℝ) :=
  Real.smoothTransition ((n + 1 : ℝ) * (q - t ^ 2)) / Real.sqrt (q + ((n + 1 : ℝ))⁻¹)

/-- The length of the radial test applied to a vector of length r. -/
@[expose] public noncomputable def hsWb_gate (n : ℕ) (t r : ℝ) :=
  r * hsWb_radial n t (r ^ 2)

private theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by
  unfold epsilon
  positivity

private theorem transition_smooth (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (transition n t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

public theorem hsWb_radial_nonneg_of_nonneg (n : ℕ) (t q : ℝ) :
    0 ≤ hsWb_radial n t q :=
  div_nonneg (Real.smoothTransition.nonneg _) (Real.sqrt_nonneg _)

public theorem hsWb_radial_deriv (n : ℕ) (t q : ℝ) (hq : 0 ≤ q) :
    HasDerivAt (hsWb_radial n t) (deriv (hsWb_radial n t) q) q ∧
      0 ≤ hsWb_radial n t q + 2 * q * deriv (hsWb_radial n t) q := by
  let e := epsilon n
  let R := Real.sqrt (q + e)
  have he : 0 < e := epsilon_pos n
  have hp : 0 < q + e := add_pos_of_nonneg_of_pos hq he
  have hR : 0 < R := Real.sqrt_pos.2 hp
  have hRsq : R ^ 2 = q + e := Real.sq_sqrt hp.le
  let b := transition n t
  have hb₀ : 0 ≤ b q := Real.smoothTransition.nonneg _
  have hb' : 0 ≤ deriv b q := by
    refine Monotone.deriv_nonneg ?_
    intro x y hxy
    exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _)
      (by positivity))
  have hdb : HasDerivAt b (deriv b q) q :=
    ((transition_smooth n t).differentiable (by simp) q).hasDerivAt
  have hds : HasDerivAt (fun s => Real.sqrt (s + e)) (1 / (2 * R)) q := by
    simpa only [Function.comp_def, id_eq, mul_one, R] using
      (Real.hasDerivAt_sqrt hp.ne').comp q ((hasDerivAt_id q).add_const e)
  have hd := hdb.div hds hR.ne'
  change HasDerivAt (hsWb_radial n t) _ q at hd
  refine ⟨hd.differentiableAt.hasDerivAt, ?_⟩
  rw [hd.deriv]
  change 0 ≤ b q / R + 2 * q * ((deriv b q * R - b q * (1 / (2 * R))) / R ^ 2)
  have hrewrite :
      b q / R + 2 * q * ((deriv b q * R - b q * (1 / (2 * R))) / R ^ 2) =
        b q * e / R ^ 3 + 2 * q * deriv b q / R := by
    field_simp [hR.ne']
    linear_combination (b q) * (hRsq)
  rw [hrewrite]
  positivity

public theorem hsWb_radial_comp_smooth {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    {Q : Ω → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQ₀ : ∀ y, 0 ≤ Q y) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y => hsWb_radial n t (Q y)) := by
  change ContDiff ℝ ∞ (fun y => transition n t (Q y) / Real.sqrt (Q y + epsilon n))
  have hp y : 0 < Q y + epsilon n := add_pos_of_nonneg_of_pos (hQ₀ y) (epsilon_pos n)
  exact ((transition_smooth n t).comp hQ).div
    ((hQ.add contDiff_const).sqrt (fun y => (hp y).ne'))
    (fun y => (Real.sqrt_pos.2 (hp y)).ne')

public theorem hsWb_gate_continuous (n : ℕ) (t : ℝ) : Continuous (hsWb_gate n t) := by
  change Continuous (fun r : ℝ => r * hsWb_radial n t (r ^ 2))
  exact continuous_id.mul (hsWb_radial_comp_smooth (contDiff_id.pow 2)
    (fun r : ℝ => sq_nonneg r) n t).continuous

public theorem hsWb_gate_bounds (n : ℕ) (t r : ℝ) (hr : 0 ≤ r) :
    0 ≤ hsWb_gate n t r ∧ hsWb_gate n t r ≤ 1 := by
  have he := epsilon_pos n
  have hp : 0 < Real.sqrt (r ^ 2 + epsilon n) := Real.sqrt_pos.2 (by positivity)
  have hs : r ≤ Real.sqrt (r ^ 2 + epsilon n) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right he.le)
  refine ⟨mul_nonneg hr (hsWb_radial_nonneg_of_nonneg n t _), ?_⟩
  change r * (transition n t (r ^ 2) / Real.sqrt (r ^ 2 + epsilon n)) ≤ 1
  rw [← mul_div_assoc, div_le_one hp]
  exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hr).trans
    ((mul_one r).le.trans hs)

public theorem hsWb_gate_tendsto (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Tendsto (fun n => hsWb_gate n t r) atTop (𝓝 (if t < r then 1 else 0)) := by
  by_cases h : t < r
  · rw [ite_eq_left h]
    have hrt : 0 < r ^ 2 - t ^ 2 := by nlinarith only [h, ht]
    have hseq : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hmul := hseq.atTop_mul_const hrt
    have hevent : ∀ᶠ n in atTop, transition n t (r ^ 2) = 1 :=
      ((tendsto_atTop.mp hmul) 1).mono fun _ hn => Real.smoothTransition.one_of_one_le hn
    have he : Tendsto epsilon atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hseq
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (he.const_add (r ^ 2))
    rw [add_zero, Real.sqrt_sq hr] at hs
    have hh := (tendsto_const_nhds (x := r)).div hs (ht.trans_lt h).ne'
    rw [div_self (ht.trans_lt h).ne'] at hh
    refine hh.congr' (hevent.mono fun n hn => ?_)
    change r / Real.sqrt (r ^ 2 + epsilon n) =
      r * (transition n t (r ^ 2) / Real.sqrt (r ^ 2 + epsilon n))
    rw [hn, div_eq_mul_inv 1, one_mul, div_eq_mul_inv r]
  · rw [ite_eq_right h]
    have hrt : r ^ 2 - t ^ 2 ≤ 0 := by
      exact sub_nonpos.mpr (pow_le_pow_left₀ hr (le_of_not_gt h) 2)
    refine tendsto_const_nhds.congr (fun n => ?_)
    change 0 = r * (transition n t (r ^ 2) / Real.sqrt (r ^ 2 + epsilon n))
    have hz : transition n t (r ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hrt)
    rw [hz, zero_div, mul_zero]

end Phi44.Proofs
