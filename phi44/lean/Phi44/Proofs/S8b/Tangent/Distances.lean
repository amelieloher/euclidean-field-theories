module

public import Phi44.Statements.S8b.MovingStop
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale conversions for the estimates between consecutive stops and
between two masses at a fixed stop, paper lines 2385–2387. -/

namespace Phi44.Proofs

open Set
open scoped Topology

/-- Uniform derivative control on the closed interval, including endpoints,
gives the bound used on each fixed-level segment. -/
public theorem tangent_within_dist {Λ : ℝ → ℝ} {a b x y L : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hc : ContDiffOn ℝ 1 Λ (Icc a b))
    (h : ∀ t ∈ Icc a b, |derivWithin Λ (Icc a b) t| ≤ L) :
    |Λ x - Λ y| ≤ L * (b - a) := by
  have hd := hc.differentiableOn one_ne_zero
  have hL : 0 ≤ L := (abs_nonneg _).trans (h x hx)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact h z hz) hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [hx.1,hy.2],
    by linarith only [hx.2,hy.1]⟩) hL)

/-- Divide by the shooting lower bound at the given level. -/
public theorem tangent_scaled_bound {b c g E v : ℝ} {n : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) (_hE : 0 ≤ E)
    (h : c * (1 + g * n) ^ (-(1 / 3 : ℝ)) * (b ^ n) ^ 2 * |v| ≤ E) :
    |v| ≤ (E / c) * ((b ^ n) ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) := by
  let W := (1 + g * n) ^ (1 / 3 : ℝ)
  have hw : 0 < W := Real.rpow_pos_of_pos (by positivity) _
  have hb₀ : 0 < (b ^ n) ^ 2 := by positivity
  have hpos : 0 < c * (b ^ n) ^ 2 := mul_pos hc hb₀
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + g * n)] at h
  change c * W⁻¹ * (b ^ n) ^ 2 * |v| ≤ E at h
  have hh : |v| * (c * (b ^ n) ^ 2) ≤ E * W := by
    have hh := mul_le_mul_of_nonneg_right h hw.le
    convert hh using 1
    field_simp [hw.ne']
  calc
    _ ≤ E * W / (c * (b ^ n) ^ 2) := (le_div_iff₀ hpos).2 hh
    _ = _ := by field_simp [hc.ne', hb₀.ne']; ring

/-- At small coupling the matched-stop error can be added to the
fixed-level error with the same summable weight. -/
public theorem tangent_couplingScale_le {g : ℝ} (hg : 0 < g) (n : ℕ) :
    couplingScale g n ≤ g := by
  have h := inv_anti₀ (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg n) :
    g⁻¹ ≤ g⁻¹ + n)
  simpa only [couplingScale, inv_inv] using h

end Phi44.Proofs
