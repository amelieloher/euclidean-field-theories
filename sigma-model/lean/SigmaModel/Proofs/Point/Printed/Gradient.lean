module

public import SigmaModel.Statements.Point.Printed
public import SigmaModel.Proofs.Point.Printed.Derivative

/-! `PointHeatGradientModel.Stmt`, L7672: the derivative bound at the diagonal and time `2T(r)`. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open PointEarlyTools PointPrinted

/-- The remaining stiffness at a length longer by the factor `√2`. -/
private theorem longer {n : ℕ} (hn : 3 ≤ n) {β r B : ℝ} (h : IsRemaining n β r B) (hB : (n : ℝ) + 1 ≤ B) :
    ∃ b, IsRemaining n β (√2 * r) b ∧ B - n ≤ b ∧ b ≤ B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
  have hr : 0 < r := zero_lt_one.trans_le h.1
  have h2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hr2 : r ≤ √2 * r := le_mul_of_one_le_left hr.le h2
  have hi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : (2 * Real.pi)⁻¹ ≤ B - n := hi.trans (by linarith)
  have hBn : 0 < B - n := by linarith
  have hlog2 : Real.log (√2) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < √2 by positivity)
    have h3 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hstep : logLength n (B - n) ≤ logLength n β - Real.log (√2 * r) := by
    rw [Real.log_mul (by positivity) hr.ne', ← sub_sub, sub_right_comm, ← h.2.2.2]
    refine le_trans ?_ (sub_le_sub_left hlog2 _)
    unfold logLength
    have hlt : Real.log B - Real.log (B - n) ≤ n := by
      rw [← Real.log_div (by linarith) hBn.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hBn)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hBn]
      nlinarith
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hmono := logLength_strictMonoOn hn
  obtain ⟨b, hb⟩ := exists_isRemaining hn (h.1.trans hr2) h.2.1
    ((hmono.monotoneOn (show (2 * Real.pi)⁻¹ ∈ Set.Ici (2 * Real.pi)⁻¹ from le_rfl) hc hc).trans hstep)
  refine ⟨b, hb, (hmono.le_iff_le hc hb.2.2.1).mp (hstep.trans hb.2.2.2.ge), ?_⟩
  refine (hmono.le_iff_le hb.2.2.1 h.2.2.1).mp ?_
  rw [hb.2.2.2, h.2.2.2]
  exact sub_le_sub_left (Real.log_le_log hr hr2) _

theorem PointHeatGradientModel.proof : PointHeatGradientModel.Stmt := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hD⟩ := derivative_model n hn a ha l hl
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨C, B₀ + n, hC, by linarith, ?_⟩
  intro β r B hB hBB R μ _ hμ x t
  obtain ⟨b, hb, hBb, hbB⟩ := longer hn hB (by linarith)
  have hBp : 0 < B := by linarith
  have hbp : 0 < b := by linarith
  have hβ := hBp.trans_le (hB.le hn)
  have hr := zero_lt_one.trans_le hB.1
  have ht : 0 < t := by dsimp only [t, pointTime]; positivity
  have hlen : pointLength β (2 * t) = √2 * r := by
    have he : β * (2 * t) = 2 * r ^ 2 := by dsimp only [t, pointTime]; field_simp
    unfold pointLength
    rw [he, Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
    exact max_eq_right (hB.1.trans (le_mul_of_one_le_left hr.le
      (by rw [Real.one_le_sqrt]; norm_num)))
  have hcl := closed_model hn hβ hμ
  obtain ⟨f, g, hf, hg, hv⟩ := corr_derivative (l := l) hcl x x (show 0 < 2 * t by positivity)
  have hcong : f = g := by
    funext i
    have hsub := (gradGraph μ).sub_mem (hf i) (hg i)
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at hsub
    exact sub_eq_zero.mp (hcl.2 _ hsub)
  subst hcong
  have hh : 2 * t / 2 = t := by ring
  rw [hh] at hf
  refine ⟨f, hf, ?_⟩
  have hbd := hD β (2 * t) b (by positivity) (by rw [hlen]; exact hb) (by linarith) R μ hμ x x _ hv
  have hsum : (∑ i, (-⟪f i, f i⟫_ℂ).re) = -∑ i, ‖f i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.neg_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h0 : 0 ≤ ∑ i, ‖f i‖ ^ 2 := by positivity
  rw [hsum, abs_neg, abs_of_nonneg h0, hlen] at hbd
  have hexp : Real.exp (-(siteDist x x : ℝ) / (√2 * r)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  have hp : 0 ≤ harmonicExponent n l - 1 := exponent_sub_one_nonneg hn hl
  have hscale : pointGradientScale n l β (√2 * r) b ^ 2 ≤ pointGradientScale n l β r B ^ 2 := by
    rw [gradientScale_sq n l hβ hbp, gradientScale_sq n l hβ hBp]
    have h2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have hr2 : r ≤ √2 * r := le_mul_of_one_le_left hr.le h2
    gcongr
  calc
    t * ∑ i, ‖f i‖ ^ 2 ≤ t * (C * pointGradientScale n l β r B ^ 2 * 1) := by
      refine mul_le_mul_of_nonneg_left (hbd.trans ?_) ht.le
      gcongr
    _ = C * (pointGradientScale n l β r B ^ 2 * pointTime β r) := by dsimp only [t]; ring
    _ = _ := by rw [scale_time n l hβ hr hBp]; ring

end SigmaModel
