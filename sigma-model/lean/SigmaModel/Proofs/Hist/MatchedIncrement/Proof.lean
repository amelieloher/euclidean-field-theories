module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Bounds
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# `HistoryMatchedIncrement` (l.hist.local/increments, P2:L2148–2154, L2182–2192)

The paper's proof is P2:L2182–2192. The agreement of one coverage probability between the
grids is proved in this folder from the given retained correspondence:
`HistoryMatchedAgreement` asks for the matched energies on the map of the match it is
applied to, and they do not pass to a match around a single site.

The hypotheses of `proof_of` are the restriction and same-grid agreement of the laws
(l.hist.local). The unconditional theorem is in `Closed/HistoryMatchedIncrement.lean`.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

public section

/-- l.hist.local/increments (P2:L2148–2154). -/
theorem proof_of (hRes : HistoryRestriction.Stmt) (hAgr : HistoryLocalAgreement.Stmt) :
    HistoryMatchedIncrement.Stmt := by
  intro α hα
  obtain ⟨v₁, hv₁, hres⟩ := hRes α hα
  obtain ⟨v₂, hv₂, hagr⟩ := hAgr α hα
  set κ := min (min v₁ v₂) 1 with hκdef
  have hκ : 0 < κ := lt_min (lt_min hv₁ hv₂) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκv₁ : κ ≤ v₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hκv₂ : κ ≤ v₂ := (min_le_left _ _).trans (min_le_right _ _)
  clear_value κ
  set v := min κ α / 16 with hvdef
  have hv : 0 < v := div_pos (lt_min hκ hα) (by norm_num)
  refine ⟨v, hv, fun n hn C P c₀ cPath sStar hC hc₀ hcPath => ?_⟩
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hres⟩ :=
    hres n hn C P c₀ cPath sStar hC hc₀ hcPath 1 one_pos
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, hb₂, hagr⟩ := hagr n hn C P c₀ cPath sStar hC hc₀ hcPath
  set K := max B₁ B₂ with hKdef
  set c := min c₁ c₂ with hcdef
  have hK : 0 < K := lt_of_lt_of_le hB₁ (le_max_left _ _)
  have hc : 0 < c := lt_min hc₁ hc₂
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  set Bf := max (thConst C α P sStar) (max (shortConst K κ) (longConst K κ α C)) with hBf
  have hBf0 : 0 < Bf := lt_of_lt_of_le (thConst_pos hC0 hα P sStar) (le_max_left _ _)
  have hthB : thConst C α P sStar ≤ Bf := le_max_left _ _
  have hshortB : shortConst K κ ≤ Bf := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlongB : longConst K κ α C ≤ Bf := le_trans (le_max_right _ _) (le_max_right _ _)
  clear_value Bf
  set M := 4 * v * Bf / c with hM
  set b₀ := max (max (max b₁ b₂) (4 * K / c)) (4 * (v * (sStar + Bf) + v * Bf * M) / c)
    with hb₀
  have h1b₀ : b₁ ≤ b₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))
  have h2b₀ : b₂ ≤ b₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))
  have hKb₀ : 4 * K / c ≤ b₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMb₀ : 4 * (v * (sStar + Bf) + v * Bf * M) / c ≤ b₀ := le_max_right _ _
  clear_value b₀
  refine ⟨Bf, c / 2, 1, b₀, hBf0, by positivity, hb₁.trans h1b₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs hi R' hR' _ X' Y' J' _ _ _ _ _ _ d' hbb hp' hs'
    hi' A A' l hA m hcap p hme E E' hE hE' hret r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' hag hag'
    h₀ h₁
  have hb1 : 1 ≤ d.b := hb₁.trans (h1b₀.trans hb)
  have hb0 : 0 < d.b := lt_of_lt_of_le zero_lt_one hb1
  have hsmall : K * Real.exp (-c * d.b) ≤ 1 / 4 := by
    have h1 : 4 * K ≤ c * d.b := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp (hKb₀.trans hb)
    have h2 : c * d.b ≤ Real.exp (c * d.b) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hH : Rare d K c κ := by
    refine ⟨facts_of HistoryNormalisation.proof hn hC hc₀ hcPath hR hp hs, ?_, hsmall⟩
    exact decay_of (α := α) (sStar := sStar)
      (hres R hR X Y J d (h1b₀.trans hb) hp hs hi) (hagr R hR X Y J d (h2b₀.trans hb))
      hp hs hi hB₁.le hB₂.le hκv₁ hκv₂
  have hH' : Rare d' K c κ := by
    refine ⟨facts_of HistoryNormalisation.proof hn hC hc₀ hcPath hR' hp' hs', ?_,
      by rw [hbb]; exact hsmall⟩
    exact decay_of (α := α) (sStar := sStar)
      (hres R' hR' X' Y' J' d' (hbb ▸ h1b₀.trans hb) hp' hs' hi')
      (hagr R' hR' X' Y' J' d' (hbb ▸ h2b₀.trans hb))
      hp' hs' hi' hB₁.le hB₂.le hκv₁ hκv₂
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log d.b := Real.log_nonneg hb1
  by_cases hlong : sStar + logarithmic Bf 1 d.b ≤ l
  swap
  · have hA' : A'.Nonempty := by
      rw [← Finset.card_pos, card_changed m]
      exact hA.card_pos
    have h1 := short_bound hH hK.le hκ hκ1 hp hr₀ hr₁ hA hag hE
    have h2 := short_bound hH' hK.le hκ hκ1 hp' hr₀' hr₁' hA' hag' hE'
    rw [card_changed m, hbb] at h2
    have hexp : Real.exp (-c * d.b) ≤ Real.exp (-(c / 2) * d.b - v * l) := by
      refine short_exp hv hc hBf0 hM hb1 (hMb₀.trans hb) ?_
      have := (not_le.mp hlong).le
      rwa [logarithmic, pow_one] at this
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : (4 * K + 2 * K * Real.exp κ * (8 / κ) ^ 2) * A.card * Real.exp (-c * d.b) +
        (4 * K + 2 * K * Real.exp κ * (8 / κ) ^ 2) * A.card * Real.exp (-c * d.b) =
        shortConst K κ * A.card * Real.exp (-c * d.b) := by
      unfold shortConst
      ring
    rw [h3]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hshortB hA0) hexp (Real.exp_pos _).le
      (mul_nonneg hBf0.le hA0)
  obtain ⟨e, hex⟩ := hret hlong
  have hl : (sStar : ℝ) + thConst C α P sStar * (1 + Real.log d.b) ≤ l := by
    refine le_trans ?_ hlong
    rw [logarithmic, pow_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hthB (by linarith))
  have Ra : Radii d d' l (l / 8) (l / 8) (l / 2) (l / 4) sStar :=
    radii_of hC hp hp' hA m hcap (threshold_facts hC0 hα hb1 hl).2.2
  have hInv1 :=
    (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hp hs).1
  have hInv2 :=
    (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath R' hR' X' Y' J' d' hp' hs').1
  have H : Matched d d' p C P c₀ cPath α sStar K c κ :=
    ⟨hH, hH', hbb, hp, hp', hme, fun r hr γ hγ hsupp => (hInv1 r hr γ hγ hsupp).1,
      fun r hr γ hγ hsupp => (hInv2 r hr γ hγ hsupp).1⟩
  refine (long_bound H hK.le hκ hκ1 hα hC0 hb1 Ra e hE hE' hex hA hr₀ hr₁ hr₀' hr₁' hag
    hag' h₀ h₁ hl).trans ?_
  rw [← hvdef]
  refine mul_le_mul (mul_le_mul_of_nonneg_right hlongB hA0) ?_ (Real.exp_pos _).le
    (mul_nonneg hBf0.le hA0)
  rw [Real.exp_le_exp]
  have := mul_pos hc hb0
  linarith

end

end SigmaModel.HistoryMatchedIncrement
