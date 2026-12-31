module

public import SigmaModel.Statements.Hist.WideMargin
public import SigmaModel.Proofs.Hist.MatchedIncrement.Closed.HistoryMatchedIncrement
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLogIncrement
import SigmaModel.Proofs.Hist.WideIncrement.PolylogLinear

/-!
# `HistoryWideIncrement` (l.hist.local/increments, P2:L2148–2154, L2182–2192)

The matched increment with the constants of the logarithmic margin above prescribed ones.
Above the new threshold the retained match is supplied, the old threshold lies below the new
one, and `HistoryMatchedIncrement` applies. Below the new threshold each of the two increments
is bounded on its own grid (`HistoryLogIncrement`, P2:L2182–2187), no retained match is used,
and the decay in the margin is paid for by half of the decay in the strength, since the margin
is at most `sStar` plus a polylogarithm of the strength.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

public section

/-- l.hist.local/increments (P2:L2148–2154), with a wide logarithmic margin. -/
theorem HistoryWideIncrement.proof : HistoryWideIncrement.Stmt := by
  intro α hα
  obtain ⟨v, hv, hMatched⟩ := HistoryMatchedIncrement.proof α hα
  obtain ⟨_, _, hLog⟩ := HistoryLogIncrement.proof α hα
  refine ⟨v, hv, fun n hn C P c₀ cPath sStar hC hc₀ hcPath B₁ Q₁ => ?_⟩
  obtain ⟨BM, cM, QM, bM, hBM, hcM, hbM, hMatched⟩ :=
    hMatched n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨BL, cL, bL, hBL, hcL, _, hLog⟩ := hLog n hn C P c₀ cPath sStar hC hc₀ hcPath
  set B := max (max BM B₁) (2 * BL) with hBdef
  set Q := max QM Q₁ with hQ
  set c := min cM (cL / 2) with hcdef
  have hBMB : BM ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB1B : B₁ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBLB : 2 * BL ≤ B := le_max_right _ _
  have hB : 0 < B := hBM.trans_le hBMB
  have hc : 0 < c := lt_min hcM (half_pos hcL)
  obtain ⟨bT, hT⟩ := HistoryWideIncrement.eventually_add_mul_one_add_log_pow_le (v * sStar)
    (v * B) Q (half_pos hcL)
  refine ⟨B, c, Q, max (max bM bL) bT, hB1B, le_max_right _ _, hB, hc,
    hbM.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs hi R' hR' _ X' Y' J' _ _ _ _ _ _ d' hbb hp' hs'
    hi' A A' l hA m hcap p hme E E' hE hE' hret r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' hag hag'
    h₀ h₁
  have hbMd : bM ≤ d.b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbLd : bL ≤ d.b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbTd : bT ≤ d.b := (le_max_right _ _).trans hb
  have hlog0 : 0 ≤ Real.log d.b := Real.log_nonneg (hbM.trans hbMd)
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  by_cases hlong : sStar + logarithmic B Q d.b ≤ l
  · have hthr : logarithmic BM QM d.b ≤ logarithmic B Q d.b :=
      mul_le_mul hBMB (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
        (pow_nonneg (by linarith) _) hB.le
    have h := hMatched R hR X Y J d hbMd hp hs hi R' hR' X' Y' J' d' hbb hp' hs' hi' A A' l hA
      m hcap p hme E E' hE hE' (fun _ => hret hlong) r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' hag hag'
      h₀ h₁
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hBMB hA0) ?_ (Real.exp_pos _).le
      (mul_nonneg hB.le hA0))
    rw [Real.exp_le_exp]
    have hcMd : c * d.b ≤ cM * d.b :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans (hbM.trans hbMd))
    linarith
  · have h1 := hLog R hR X Y J d hbLd hp hs hi E hE r₀ hr₀ r₁ hr₁ A hag
    have h2 := hLog R' hR' X' Y' J' d' (hbb ▸ hbLd) hp' hs' hi' E' hE' r₀' hr₀' r₁' hr₁' A' hag'
    rw [HistoryMatchedIncrement.card_changed m, hbb] at h2
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have hexp : Real.exp (-cL * d.b) ≤ Real.exp (-c * d.b - v * l) := by
      rw [Real.exp_le_exp]
      have hl : (l : ℝ) ≤ sStar + B * (1 + Real.log d.b) ^ Q := (not_le.mp hlong).le
      have hvl : v * l ≤ cL / 2 * d.b := by
        refine (mul_le_mul_of_nonneg_left hl hv.le).trans ?_
        rw [mul_add, ← mul_assoc]
        exact hT d.b hbTd
      have hcd : c * d.b ≤ cL / 2 * d.b :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans (hbM.trans hbMd))
      linarith
    calc BL * A.card * Real.exp (-cL * d.b) + BL * A.card * Real.exp (-cL * d.b)
        = 2 * BL * A.card * Real.exp (-cL * d.b) := by ring
      _ ≤ B * A.card * Real.exp (-c * d.b - v * l) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hBLB hA0) hexp (Real.exp_pos _).le
          (mul_nonneg hB.le hA0)

end

end SigmaModel
