module

public import KPZ.Defs.Sec08

/-!
# Heat density comparisons for the removal proof

The density ratio from Step 2 of the proof of Lemma 8.5 and the midpoint density bound
from Step 4, with the time parameter of the planar heat kernel equal to its
variance in each coordinate.
-/

namespace KPZ.Removal

private theorem heatKernel_le_center {t : ℝ} (ht : 0 < t) (u : Plane) :
    heatKernel t u ≤ (2 * Real.pi * t)⁻¹ := by
  unfold heatKernel
  have hexp : Real.exp (-‖u‖ ^ 2 / (2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) hexp

private theorem heatKernel_center {t : ℝ} :
    heatKernel t (0 : Plane) = (2 * Real.pi * t)⁻¹ := by
  simp [heatKernel]

/-- The restriction to its first `r` units of a relative bridge of duration `h`
has density at most `3/2` relative to the motion whose drift joins its endpoints. -/
public theorem ratio_bridge_density_le {r h : ℝ} (hr : 0 < r) (hh : 3 * r ≤ h) (u : Plane) :
    heatKernel (2 * (h - r)) u / heatKernel (2 * h) (0 : Plane) ≤ 3 / 2 := by
  have hhr : 0 < h - r := by linarith
  have hh0 : 0 < h := by linarith
  rw [heatKernel_center]
  have hpos : 0 < (2 * Real.pi * (2 * h))⁻¹ := by positivity
  calc
    _ ≤ (2 * Real.pi * (2 * (h - r)))⁻¹ / (2 * Real.pi * (2 * h))⁻¹ :=
      div_le_div_of_nonneg_right (heatKernel_le_center (by positivity) u) hpos.le
    _ = h / (h - r) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ 3 / 2 := (div_le_iff₀ hhr).2 (by linarith)

/-- A pair of independently sampled midpoints has variance per coordinate in
`[2 * r / (2 + r), r]` after taking the difference. Its density about its mean
is bounded by a constant times `r` times the square of the relative free density. -/
public theorem ratio_midpoint_density_le {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 2 * r / (2 + r) ≤ s) (hsr : s ≤ r) (u : Plane) :
    heatKernel s u ≤ 12 * Real.pi * r * heatKernel (2 * r) u ^ 2 := by
  have hs0 : 0 < s := (by positivity : 0 < 2 * r / (2 + r)).trans_le hs
  have hratio : r / s ≤ 3 / 2 := by
    apply (div_le_iff₀ hs0).2
    have h := (div_le_iff₀ (by positivity : 0 < 2 + r)).1 hs
    nlinarith only [h, mul_nonneg hs0.le (sub_nonneg.2 hr1)]
  have he : Real.exp (-‖u‖ ^ 2 / (2 * s)) ≤ Real.exp (-‖u‖ ^ 2 / (2 * r)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hfree : 0 ≤ heatKernel r u := by unfold heatKernel; positivity
  calc
    heatKernel s u ≤ (2 * Real.pi * s)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * r)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (r / s) * heatKernel r u := by
      unfold heatKernel
      field_simp [Real.pi_ne_zero]
    _ ≤ (3 / 2) * heatKernel r u := mul_le_mul_of_nonneg_right hratio hfree
    _ = 12 * Real.pi * r * heatKernel (2 * r) u ^ 2 := by
      unfold heatKernel
      rw [mul_pow, ← Real.exp_nat_mul]
      have hex : (2 : ℝ) * (-‖u‖ ^ 2 / (2 * (2 * r))) = -‖u‖ ^ 2 / (2 * r) := by
        field_simp
      rw [Nat.cast_ofNat, hex]
      field_simp [Real.pi_ne_zero]
      ring

end KPZ.Removal
