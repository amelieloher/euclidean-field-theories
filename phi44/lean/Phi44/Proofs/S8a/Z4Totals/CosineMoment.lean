module

public import Phi44.Defs.S8a.Tensor
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Reading the second moment from a cosine series

A dominated quadratic difference quotient gives minus one half of the
second moment on the first coordinate axis (paper lines 1752–1756).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Z4Totals

private theorem cos_sub_one (a r : ℝ) :
    (Real.cos (r * a) - 1) / r ^ 2 = -2 * (Real.sin (r * (a / 2)) / r) ^ 2 := by
  have hc := Real.cos_two_mul (r * (a / 2))
  rw [show 2 * (r * (a / 2)) = r * a by ring] at hc
  rw [hc, div_pow]
  have hs := Real.sin_sq_add_cos_sq (r * (a / 2))
  rw [show 2 * Real.cos (r * (a / 2)) ^ 2 - 1 - 1 = -2 * Real.sin (r * (a / 2)) ^ 2 by
    linarith only [hs]]
  ring

public theorem cosine_second_quotient {K : Site → ℝ}
    (hK : Summable K) (hW : Summable (fun x => (x 0 : ℝ) ^ 2 * K x)) :
    Tendsto (fun r : ℝ => ((∑' x : Site, K x * Real.cos (r * (x 0 : ℝ))) - ∑' x, K x) / r ^ 2)
      (𝓝[≠] 0) (𝓝 (-(secondMomentZ4 K) / 2)) := by
  let w (x : Site) := (x 0 : ℝ) ^ 2 * K x
  have hB : Summable fun x => |w x| / 2 := (hW.abs.div_const 2)
  have hsin (a : ℝ) :
      Tendsto (fun r : ℝ => Real.sin (r * a) / r) (𝓝[≠] 0) (𝓝 a) := by
    have hp : HasDerivAt (fun r : ℝ => r * a) a 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const a
    have hh := (Real.hasDerivAt_sin ((fun r : ℝ => r * a) 0)).comp 0 hp
    simp only [Function.comp_def, zero_mul, Real.cos_zero, one_mul] at hh
    apply (hasDerivAt_iff_tendsto_slope.mp hh).congr
    intro r
    simp only [slope_def_field, zero_mul, Real.sin_zero, sub_zero]
  have hl (x : Site) :
      Tendsto (fun r : ℝ => K x * ((Real.cos (r * (x 0 : ℝ)) - 1) / r ^ 2))
        (𝓝[≠] 0) (𝓝 (-w x / 2)) := by
    simp_rw [cos_sub_one]
    convert (((hsin ((x 0 : ℝ) / 2)).pow 2).const_mul (-2 : ℝ)).const_mul (K x) using 2
    unfold w
    ring
  have hm (r : ℝ) (x : Site) :
      ‖K x * ((Real.cos (r * (x 0 : ℝ)) - 1) / r ^ 2)‖ ≤ |w x| / 2 := by
    have hh : |Real.sin (r * ((x 0 : ℝ) / 2)) / r| ≤ |(x 0 : ℝ) / 2| := by
      by_cases hr : r = 0
      · simp [hr]
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr hr), ← abs_mul, mul_comm ((x 0 : ℝ) / 2)]
        exact Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, sq_abs] at hsq
    simp only [cos_sub_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, w,
      abs_of_nonneg (sq_nonneg (Real.sin (r * ((x 0 : ℝ) / 2)) / r)),
      abs_of_nonneg (sq_nonneg (x 0 : ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (abs_nonneg (K x))]
  have hh := tendsto_tsum_of_dominated_convergence hB hl
    (Eventually.of_forall fun r x => hm r x)
  have he : (∑' x : Site, -w x / 2) = -(secondMomentZ4 K) / 2 := by
    rw [tsum_div_const, tsum_neg]
    rfl
  rw [he] at hh
  apply hh.congr
  intro r
  have hcos : Summable fun x => K x * Real.cos (r * (x 0 : ℝ)) :=
    hK.abs.of_norm_bounded fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simp_rw [show ∀ x : Site, K x * ((Real.cos (r * (x 0 : ℝ)) - 1) / r ^ 2) =
      (K x * Real.cos (r * (x 0 : ℝ)) - K x) / r ^ 2 by intro x; ring]
  rw [tsum_div_const, Summable.tsum_sub hcos hK]

end Phi44.Proofs.Z4Totals
