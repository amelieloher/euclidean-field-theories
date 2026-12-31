module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Estimates from testing the massive centered form at two lengths.
The scalar resolvent identity is obtained by interchanging the two tests. -/

public section

open Filter
open scoped InnerProductSpace Topology

namespace Phi44.Proofs.S12Spectral

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem pairSymm (x y : E) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm y x, Complex.conj_re]

private theorem selfRe (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private theorem squareSub (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
  norm_sub_sq (𝕜 := ℂ) x y

/-- Two tested equations give the scalar resolvent identity. -/
theorem scalarResolventIdentity {w : ℝ → E} {d : ℝ → V} {a s : ℝ → ℝ}
    (h : ∀ r > 0, ∀ t > 0,
      (⟪d t, d r⟫_ℂ).re + s r * (⟪w t, w r⟫_ℂ).re = a t)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    a r - a t = (s t - s r) * (⟪w t, w r⟫_ℂ).re := by
  have he := h t ht r hr
  rw [pairSymm (d r) (d t), pairSymm (w r) (w t)] at he
  linear_combination h r hr t ht - he

/-- Subtracting the tested equations bounds the difference of the fluctuations. -/
theorem resolventDifference {w : ℝ → E} {d : ℝ → V} {a s : ℝ → ℝ}
    (h : ∀ r > 0, ∀ t > 0,
      (⟪d t, d r⟫_ℂ).re + s r * (⟪w t, w r⟫_ℂ).re = a t)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hs : 0 < s r) :
    ‖w r - w t‖ ≤ |s t - s r| * ‖w t‖ / s r := by
  have hrr := h r hr r hr
  have htt := h t ht t ht
  simp only [selfRe] at hrr htt
  have hrt := h r hr t ht
  have htr := h t ht r hr
  rw [pairSymm (d r) (d t), pairSymm (w r) (w t)] at htr
  have he : ‖d r - d t‖ ^ 2 + s r * ‖w r - w t‖ ^ 2 =
      (s t - s r) * (⟪w t, w r - w t⟫_ℂ).re := by
    rw [squareSub, squareSub, pairSymm (d r) (d t), pairSymm (w r) (w t),
      inner_sub_right, Complex.sub_re, selfRe]
    linear_combination hrr + htt - hrt - htr
  have hb : (s t - s r) * (⟪w t, w r - w t⟫_ℂ).re ≤
      |s t - s r| * (‖w t‖ * ‖w r - w t‖) := by
    calc
      _ ≤ |(s t - s r) * (⟪w t, w r - w t⟫_ℂ).re| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
          (abs_nonneg _)
  by_cases hz : ‖w r - w t‖ = 0
  · rw [hz]
    positivity
  apply (le_div_iff₀ hs).2
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  calc
    ‖w r - w t‖ * s r * ‖w r - w t‖ =
        s r * ‖w r - w t‖ ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      linarith only [he, hb, sq_nonneg ‖d r - d t‖]

/-- The diagonal energy and the energy increment, in the mass parameter. -/
theorem centeredEnergy {w : ℝ → E} {d : ℝ → V} {a s : ℝ → ℝ}
    (h : ∀ r > 0, ∀ t > 0,
      (⟪d t, d r⟫_ℂ).re + s r * (⟪w t, w r⟫_ℂ).re = a t)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hs : 0 ≤ s r) (hst : s r ≤ s t) :
    ‖d r‖ ^ 2 + s r * ‖w r‖ ^ 2 = a r ∧
    ‖d r - d t‖ ^ 2 ≤ a r - a t := by
  have hrr := h r hr r hr
  have htt := h t ht t ht
  simp only [selfRe] at hrr htt
  refine ⟨hrr, ?_⟩
  have he : ‖d r - d t‖ ^ 2 + s r * ‖w r - w t‖ ^ 2 +
      (s t - s r) * ‖w t‖ ^ 2 = a r - a t := by
    rw [squareSub, squareSub, pairSymm (d r) (d t), pairSymm (w r) (w t)]
    linear_combination hrr + htt - 2 * h r hr t ht
  linarith only [he, mul_nonneg hs (sq_nonneg ‖w r - w t‖),
    mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg ‖w t‖)]

/-- Differentiation of the scalar resolvent identity at positive lengths. -/
theorem coefficientDerivative {w : ℝ → E} {d : ℝ → V} {a : ℝ → ℝ}
    (h : ∀ r > 0, ∀ t > 0,
      (⟪d t, d r⟫_ℂ).re + (r ^ 2)⁻¹ * (⟪w t, w r⟫_ℂ).re = a t)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt a (2 * ‖w r‖ ^ 2 / r ^ 3) r := by
  let s (t : ℝ) := (t ^ 2)⁻¹
  have hs : HasDerivAt s (-(2 / r ^ 3)) r := by
    convert ((hasDerivAt_id r).pow 2).inv (pow_ne_zero _ hr.ne') using 1
    · rfl
    · norm_num [id, Pi.pow_apply]
      field_simp
  have hp : ∀ᶠ t in 𝓝 r, 0 < t := lt_mem_nhds hr
  have hw : ContinuousAt w r := by
    change Tendsto w (𝓝 r) (𝓝 (w r))
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a := fun t => |s r - s t| * ‖w r‖ / s t)
    · filter_upwards [hp] with t ht
      exact resolventDifference h ht hr (inv_pos.mpr (sq_pos_of_pos ht))
    · have hcont : ContinuousAt (fun t => |s r - s t| * ‖w r‖ / s t) r :=
        ((continuousAt_const.sub hs.continuousAt).abs.mul continuousAt_const).div
          hs.continuousAt (inv_ne_zero (pow_ne_zero _ hr.ne'))
      simpa only [ContinuousAt, sub_self, abs_zero, zero_mul, zero_div] using hcont
  have hi : ContinuousAt (fun t => (⟪w r, w t⟫_ℂ).re) r :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.inner hw)
  have he : slope a r =ᶠ[𝓝[≠] r]
      fun t => -(slope s r t) * (⟪w r, w t⟫_ℂ).re := by
    filter_upwards [nhdsWithin_le_nhds hp] with t ht
    rw [slope_def_field, slope_def_field, scalarResolventIdentity h ht hr]
    change (s r - s t) * _ / _ = -((s t - s r) / _) * _
    ring
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Tendsto.congr' he.symm
  have htend := (hs.tendsto_slope.neg).mul (hi.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [neg_neg, selfRe, div_mul_eq_mul_div,
    mul_comm (‖w r‖ ^ 2) 2] using htend

end Phi44.Proofs.S12Spectral
