module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scalar estimates for the fixed-level Gaussian comparison

The square-root and zero-mode estimates are from `p.fixed`, lines 2432–2436.
The modulus combines the large-displacement bound at line 2430 with the
small-displacement bound at lines 2438–2441.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Fixed

/-- Scalar square-root estimate for the common Gaussian coupling (line 2436). -/
public theorem sq_sqrt_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 ≤ |a - b| := by
  have ordered {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
      (√v - √u) ^ 2 ≤ v - u := by
    have hprod := mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr (Real.sqrt_le_sqrt hv))
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans hv), hprod]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered hb h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, ← neg_sub, neg_sq]
    exact ordered ha h

/-- The normalized contribution of the zero mode at two positive masses (line 2434). -/
public theorem zero_mode_le {t t' N : ℝ} (hs : 1 ≤ t * N ^ 2) (hs' : 1 ≤ t' * N ^ 2) :
    N⁻¹ ^ 4 * (|t - t'| / (t * t')) ≤ |t - t'| := by
  have h : 1 ≤ N ^ 4 * (t * t') := by
    calc
      1 ≤ (t * N ^ 2) * (t' * N ^ 2) := one_le_mul_of_one_le_of_one_le hs hs'
      _ = N ^ 4 * (t * t') := by ring
  rw [inv_pow, div_eq_mul_inv, mul_left_comm, ← mul_inv]
  exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ h)

/-- The mass contribution in Step 4, with its prescribed value at zero. -/
@[expose] public noncomputable def massModulus (h : ℝ) : ℝ :=
  h * Real.log (2 + h⁻¹)

public theorem massModulus_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ massModulus h := by
  unfold massModulus
  exact mul_nonneg hh (Real.log_nonneg (by linarith only [inv_nonneg.mpr hh]))

public theorem massModulus_tendsto_zero : Tendsto massModulus (𝓝[≥] 0) (𝓝 0) := by
  have heq : ∀ h ∈ Set.Ici (0 : ℝ),
      massModulus h = h * Real.log (2 * h + 1) - h * Real.log h := by
    intro h hh
    rcases hh.eq_or_lt with rfl | hh
    · simp [massModulus]
    rw [massModulus, ← mul_sub, ← Real.log_div (by positivity) hh.ne']
    congr 2
    field_simp
  have hcont : ContinuousAt (fun h : ℝ => h * Real.log (2 * h + 1) - h * Real.log h) 0 :=
    (continuousAt_id.mul ((continuous_const.mul continuous_id |>.add continuous_const).continuousAt.log
      (by norm_num))).sub Real.continuous_mul_log.continuousAt
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
  simp only [zero_mul, sub_zero] at hlim
  exact hlim.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun h hh => (heq h hh).symm)

end Phi44.Proofs.Fixed
