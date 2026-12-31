module

public import SigmaModel.Defs.Stiff.Potential

/-!
# The predictions and matched frames at two fields, order zero
For `FrameFieldDifference` (P2:L2684–2688). A changed spin differs by at most `4τ` times the
length of a path back to agreement, and the prediction tail sums these lengths. Here `δ Y` is the
distance from the block of the fine site to the block `Y`.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.FrameFieldDifference

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The prediction is close to the spin of the block of the site. -/
theorem norm_sum_sub_anchor_le {p : ι → ℝ} {δ : ι → ℕ} {a B τ M : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hrow : ∑ Y, p Y = 1) (hp : ∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y))
    (w : ι → Amb n) (i : ι) (hw : ∀ Y, ‖w Y - w i‖ ≤ δ Y * (2 * τ))
    (hM : ∑ Y, (δ Y : ℝ) * Real.exp (-a * δ Y) ≤ M) :
    ‖(∑ Y, p Y • w Y) - w i‖ ≤ 2 * τ * B * M := by
  have h : (∑ Y, p Y • w Y) - w i = ∑ Y, p Y • (w Y - w i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  have hY (Y : ι) : ‖p Y • (w Y - w i)‖ ≤ 2 * τ * B * ((δ Y : ℝ) * Real.exp (-a * δ Y)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hp Y) (hw Y) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => hY Y).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- Two predictions differ by the tail of the prediction kernel beyond the changed set. -/
theorem norm_sum_sub_sum_le {p : ι → ℝ} {δ : ι → ℕ} {a B τ M r : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hp : ∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y))
    (w₀ w₁ : ι → Amb n) (i : ι) (hi : w₀ i = w₁ i)
    (hw₀ : ∀ Y, ‖w₀ Y - w₀ i‖ ≤ δ Y * (2 * τ)) (hw₁ : ∀ Y, ‖w₁ Y - w₁ i‖ ≤ δ Y * (2 * τ))
    (hr : ∀ Y, w₀ Y ≠ w₁ Y → r ≤ δ Y)
    (hM : ∑ Y, (δ Y : ℝ) * Real.exp (-(a / 2) * δ Y) ≤ M) :
    ‖(∑ Y, p Y • w₁ Y) - ∑ Y, p Y • w₀ Y‖ ≤ 4 * τ * B * M * Real.exp (-(a / 2) * r) := by
  have h : (∑ Y, p Y • w₁ Y) - ∑ Y, p Y • w₀ Y = ∑ Y, p Y • (w₁ Y - w₀ Y) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  have hY (Y : ι) : ‖p Y • (w₁ Y - w₀ Y)‖ ≤
      4 * τ * B * Real.exp (-(a / 2) * r) * ((δ Y : ℝ) * Real.exp (-(a / 2) * δ Y)) := by
    by_cases hc : w₀ Y = w₁ Y
    · rw [hc, sub_self, smul_zero, norm_zero]
      positivity
    have hd : ‖w₁ Y - w₀ Y‖ ≤ δ Y * (4 * τ) := by
      have e : w₁ Y - w₀ Y = (w₁ Y - w₁ i) - (w₀ Y - w₀ i) := by
        rw [hi]
        abel
      rw [e]
      exact (norm_sub_le _ _).trans ((add_le_add (hw₁ Y) (hw₀ Y)).trans_eq (by ring))
    have he : Real.exp (-a * δ Y) ≤
        Real.exp (-(a / 2) * r) * Real.exp (-(a / 2) * δ Y) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hr Y hc) (show 0 ≤ a / 2 by positivity)
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul ((hp Y).trans (mul_le_mul_of_nonneg_left he hB)) hd (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => hY Y).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring)

/-- The normalization is Lipschitz near the unit sphere. -/
theorem norm_hat_sub_hat_le {p q : Amb n} (hp : p ≠ 0) (hq : 1 / 2 ≤ ‖q‖) :
    ‖hat p - hat q‖ ≤ 4 * ‖p - q‖ := by
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hq
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have e : hat p - hat q = ‖q‖⁻¹ • (p - q) + (‖p‖⁻¹ - ‖q‖⁻¹) • p := by
    simp only [hat, smul_sub, sub_smul]
    abel
  have h2 : ‖(‖p‖⁻¹ - ‖q‖⁻¹) • p‖ ≤ ‖q‖⁻¹ * ‖p - q‖ := by
    have h : |‖p‖⁻¹ - ‖q‖⁻¹| * ‖p‖ = ‖q‖⁻¹ * |‖q‖ - ‖p‖| := by
      rw [inv_sub_inv hp0.ne' hq0.ne', abs_div, abs_mul, abs_norm, abs_norm]
      field_simp
    rw [norm_smul, Real.norm_eq_abs, h, norm_sub_rev p q]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le q p) (by positivity)
  have hi : ‖q‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hq0 two_pos]
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm]
  refine (add_le_add le_rfl h2).trans ?_
  have := mul_le_mul_of_nonneg_right hi (norm_nonneg (p - q))
  linarith

/-- The short transport between close unit vectors moves a tangent vector little. -/
theorem norm_transport_sub_le {T T' v : Amb n} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1)
    (hv : inner ℝ T v = 0) (h : 0 ≤ inner ℝ T T') :
    ‖transport T T' v - v‖ ≤ 2 * ‖T' - T‖ * ‖v‖ := by
  have hin : |inner ℝ T' v| ≤ ‖T' - T‖ * ‖v‖ := by
    have e : inner ℝ T' v = inner ℝ (T' - T) v := by rw [inner_sub_left, hv, sub_zero]
    rw [e]
    exact abs_real_inner_le_norm _ _
  have hc : |inner ℝ T' v / (1 + inner ℝ T T')| ≤ ‖T' - T‖ * ‖v‖ := by
    rw [abs_div, abs_of_pos (show 0 < 1 + inner ℝ T T' by linarith),
      div_le_iff₀ (by linarith)]
    exact hin.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hs : ‖T + T'‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hT, hT']; norm_num)
  have e : transport T T' v - v = -((inner ℝ T' v / (1 + inner ℝ T T')) • (T + T')) := by
    rw [transport]
    abel
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hc hs (norm_nonneg _) (by positivity)).trans_eq (by ring)

end SigmaModel.FrameFieldDifference
