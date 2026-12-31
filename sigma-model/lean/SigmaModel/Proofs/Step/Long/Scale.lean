module

public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! Scale absorption for the prediction remainder of MovedLong (L1875–L1878). -/

public section

namespace SigmaModel.MovedLongAux

/-- The error of the prediction comparison, in old chord units, absorbs the
fifty-six powers of the window from derivatives two through eight. -/
theorem scaled_error {X : StepData} {m m₀ s : ℕ} {K K₀ J D : ℝ}
    (h : X.IsLarge s J) (hm : m₀ ≤ m) (hs : m + 57 ≤ s)
    (hK₀ : 1 ≤ K₀) (hK : K₀ ≤ K) (hD : 1 ≤ D)
    (hJ : 4 * K * D ^ 56 ≤ J) (hu : X.u ≤ 1 / 4) :
    K₀ * X.big ^ m₀ * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K₀)) *
      (D * X.big) ^ 56 ≤ X.u := by
  let C := K * D ^ 56
  have hK' : 1 ≤ K := hK₀.trans hK
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hD)
  have hcoeff : 4 * C ≤ J := by dsimp [C]; linarith
  have hJ' : 1 ≤ J := by linarith
  have hsmall := Tools.big_pow_mul_u (zero_le_one.trans hJ') hs h
  have hbig := h.normal.big
  have hu₀ := h.ratioU.1
  have hcu : C * X.big ^ (m + 56) * X.u ≤ 1 / 2 := by
    nlinarith only [hsmall,
      mul_le_mul_of_nonneg_right hcoeff
        (show 0 ≤ X.big ^ (m + 56) * X.u by positivity)]
  have htail : C * X.big ^ (m + 56) * Real.exp (-(X.M : ℝ) / J) ≤ X.u ^ 2 :=
    Tools.tail_le_u_sq h (by omega) (by omega) (zero_le_one.trans hC) hcoeff (Real.exp_nonneg _)
      h.tail
  have hrate : Real.exp (-(X.M : ℝ) / K₀) ≤ Real.exp (-(X.M : ℝ) / J) := by
    apply Real.exp_le_exp.mpr
    have hKJ : K₀ ≤ J := by
      have hle : K ≤ C := le_mul_of_one_le_right (zero_le_one.trans hK') (one_le_pow₀ hD)
      linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zero_lt_one.trans_le hK₀) hKJ
  calc
    _ ≤ K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / J)) *
        (D * X.big) ^ 56 := by
      gcongr
    _ = C * X.big ^ (m + 56) * X.u * X.u +
        C * X.big ^ (m + 56) * Real.exp (-(X.M : ℝ) / J) := by
      dsimp [C]
      rw [mul_pow, pow_add]
      ring
    _ ≤ X.u / 2 + X.u ^ 2 := by
      exact add_le_add (by nlinarith only [mul_le_mul_of_nonneg_right hcu hu₀.le]) htail
    _ ≤ _ := by nlinarith only [mul_nonneg hu₀.le (sub_nonneg.mpr hu)]

end SigmaModel.MovedLongAux
