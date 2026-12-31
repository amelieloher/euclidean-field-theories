module

public import YMFlow.M3.Proofs.Kernels.SyGen

/-!
# l.kernels, helper: Euclidean versus sup norms in the classes at infinity

`‖x‖ ≤ |x| ≤ 2‖x‖`; a smooth function with the bounds `C|x|^{s-q}(1 + log 2 + log(2+|x|))` for `|x| ≥ 1` is in
`S^{s,1}` (on the compact rest, `‖x‖ ≥ 1/4`, by continuity).
-/

@[expose] public section

noncomputable section

open Set Metric

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

lemma enorm4_rpow_le {x : Dir → ℝ} (hx : x ≠ 0) (e : ℝ) : enorm4 x ^ e ≤ 2 ^ |e| * ‖x‖ ^ e := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := Lib.Poly.norm_le_enorm4 x
  have h2 := Lib.Poly.enorm4_le x
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he, ← Real.mul_rpow (by norm_num) h0.le]
    exact Real.rpow_le_rpow (by linarith) h2 he
  · calc enorm4 x ^ e ≤ ‖x‖ ^ e := Real.rpow_le_rpow_of_nonpos h0 h1 he.le
      _ ≤ 2 ^ |e| * ‖x‖ ^ e := le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow (by norm_num) (abs_nonneg _))

lemma norm_rpow_le {x : Dir → ℝ} (hx : x ≠ 0) (e : ℝ) : ‖x‖ ^ e ≤ 2 ^ |e| * enorm4 x ^ e := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := Lib.Poly.norm_le_enorm4 x
  have h2 := Lib.Poly.enorm4_le x
  rcases le_or_gt 0 e with he | he
  · calc ‖x‖ ^ e ≤ enorm4 x ^ e := Real.rpow_le_rpow h0.le h1 he
      _ ≤ 2 ^ |e| * enorm4 x ^ e := le_mul_of_one_le_left (Real.rpow_nonneg (Lib.Misc.enorm4_nonneg x) _)
          (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  · have h3 : enorm4 x / 2 ≤ ‖x‖ := by linarith
    have h4 : 0 < enorm4 x / 2 := by linarith
    calc ‖x‖ ^ e ≤ (enorm4 x / 2) ^ e := Real.rpow_le_rpow_of_nonpos h4 h3 he.le
      _ = 2 ^ |e| * enorm4 x ^ e := by
          rw [Real.div_rpow (Lib.Misc.enorm4_nonneg x) (by norm_num), abs_of_neg he, Real.rpow_neg (by norm_num),
            div_eq_mul_inv, mul_comm]

lemma rpow_ge_quarter {x : Dir → ℝ} (hx : 1 / 4 ≤ ‖x‖) (hx1 : ‖x‖ ≤ 1) (e : ℝ) :
    (4 : ℝ) ^ (-|e|) ≤ ‖x‖ ^ e := by
  have h0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) he
  · calc (4 : ℝ) ^ (-|e|) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
      _ ≤ ‖x‖ ^ e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 hx1 he.le

/-- The constant comparing `1 + log 2 + log(2+|x|)` with `log(2+‖x‖)`. -/
def cL : ℝ := (1 + 2 * Real.log 2) / Real.log 2 + 1

lemma logE_le (x : Dir → ℝ) : 1 + Real.log 2 + Real.log (2 + enorm4 x) ≤ cL * Lg x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := log_two_le_Lg x
  have h1 : Real.log (2 + enorm4 x) ≤ Real.log 2 + Lg x := by
    rw [Lg, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by linarith [Lib.Misc.enorm4_nonneg x]) (by linarith [Lib.Poly.enorm4_le x, norm_nonneg x])
  have h2 : 1 + 2 * Real.log 2 ≤ (1 + 2 * Real.log 2) / Real.log 2 * Lg x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  unfold cL
  nlinarith

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **From bounds for `|x| ≥ 1` (Euclidean) to the class `S^{s,1}`.** -/
lemma isCl_of_far {f : (Dir → ℝ) → F} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ q : ℕ, ∃ C, ∀ x, 1 ≤ enorm4 x →
      ‖iteratedFDeriv ℝ q f x‖ ≤ C * enorm4 x ^ (s - q) * (1 + Real.log 2 + Real.log (2 + enorm4 x))) :
    IsCl s 1 f := by
  refine ⟨hf.contDiffOn, fun q => ?_⟩
  obtain ⟨C, hC⟩ := h q
  obtain ⟨B, hB0, hB⟩ := exists_bound_ball hf q
  set e : ℝ := s - q
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|C| * 2 ^ |e| * cL + B * 4 ^ |e| / Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have hxne : x ≠ 0 := norm_pos_iff.1 hx0
  rw [iteratedFDerivWithin_Uo q (mem_Uo hx)]
  have hw : 0 ≤ wt e 1 x := wt_nonneg _ _ _
  have hcL : 0 ≤ cL := by unfold cL; positivity
  have hT1 : 0 ≤ |C| * 2 ^ |e| * cL * wt e 1 x := by positivity
  have hT2 : 0 ≤ B * 4 ^ |e| / Real.log 2 * wt e 1 x := by positivity
  rw [add_mul]
  rcases le_or_gt 1 (enorm4 x) with h1 | h1
  · refine le_trans ?_ (le_add_of_nonneg_right hT2)
    have h3 := enorm4_rpow_le hxne e
    have h4 := logE_le x
    have h5 : 0 ≤ 1 + Real.log 2 + Real.log (2 + enorm4 x) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + enorm4 x by linarith); linarith
    calc ‖iteratedFDeriv ℝ q f x‖ ≤ C * enorm4 x ^ e * (1 + Real.log 2 + Real.log (2 + enorm4 x)) := hC x h1
      _ ≤ |C| * enorm4 x ^ e * (1 + Real.log 2 + Real.log (2 + enorm4 x)) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * (2 ^ |e| * ‖x‖ ^ e) * (cL * Lg x) := by gcongr
      _ = |C| * 2 ^ |e| * cL * wt e 1 x := by simp only [wt, pow_one]; ring
  · refine le_trans ?_ (le_add_of_nonneg_left hT1)
    have hx1 : ‖x‖ ≤ 1 := (Lib.Poly.norm_le_enorm4 x).trans h1.le
    have h3 := rpow_ge_quarter hx hx1 e
    have h4 := log_two_le_Lg x
    have h5 : (4 : ℝ) ^ |e| * (4 : ℝ) ^ (-|e|) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ q f x‖ ≤ B := hB x hx1
      _ = B * 4 ^ |e| / Real.log 2 * ((4 : ℝ) ^ (-|e|) * Real.log 2) := by
          field_simp
          rw [mul_assoc, h5, mul_one]
      _ ≤ B * 4 ^ |e| / Real.log 2 * wt e 1 x := by
          gcongr
          simp only [wt, pow_one]
          exact mul_le_mul h3 h4 hl2.le (Real.rpow_nonneg hx0.le _)

end Space

end YMFlow.M3.Proofs.Kernels
