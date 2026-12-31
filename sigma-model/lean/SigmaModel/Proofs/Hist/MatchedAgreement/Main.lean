module

public import SigmaModel.Proofs.Hist.MatchedAgreement.Compare

/-!
# l.hist.local/agree across grids (P2:L2176–2180): `HistoryMatchedAgreement`

The input is u.hist.restrict (`HistoryRestriction.Stmt`, P2:L2159–2169).

* With radius zero it gives the coverage bound: the law is within `|A| e^{-cb}` of the empty
  collection, where the two tests agree. This settles every margin below the logarithmic one.
* At a long margin both laws are restricted to histories in the quarter neighbourhood, within
  the common size limit. The retained match identifies the restricted spaces; the energies
  differ by the matched estimate at half the margin, and this is interpolated with the
  coverage bound.

`HistoryMatchedAgreement.large_margin` is the same estimate for **every** sufficiently large
constant of the logarithmic margin and every power. A user may thus take these above the
constants of `HistoryRetainedMatch`, which supplies the premise on the retained match.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

/-- The estimate of `HistoryMatchedAgreement.Stmt`, for all large constants of the margin. -/
theorem HistoryMatchedAgreement.large_margin (hRes : HistoryRestriction.Stmt) :
    ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
    ∀ n : ℕ, 3 ≤ n →
      ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
      1 ≤ C → 0 < c₀ → 0 < cPath →
      ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ Q : ℕ, ∃ (c b₀ : ℝ), 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
      ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        [Fintype J] [LinearOrder J],
      ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
        RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
      ∀ R' : ℕ, 3 ≤ R' → ∀ [NeZero R'],
      ∀ (X' Y' J' : Type) [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y']
        [Fintype J'] [LinearOrder J'],
      ∀ d' : StepData X' Y' (Site R' R') J' n, d'.b = d.b →
        RuleProperties d' C P c₀ cPath → RuleSmooth d' C P → Incoming d' C P α sStar →
      ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) l, A.Nonempty →
      ∀ m : Compact.Match A A' l, (m.sameGrid = true → d.cap = d'.cap) →
      ∀ p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m,
        MatchedEnergy d d' p C P α sStar →
      ∀ E E', MeasurableSet E → MeasurableSet E' →
      ∀ r ∈ d.chart, ∀ r' ∈ d'.chart, p.agree r r' →
      ∀ F : d.Collection → ℂ, ∀ F' : d'.Collection → ℂ,
        localTest d A F → localTest d' A' F' → (∀ γ, ‖F γ‖ ≤ 1) →
        (∀ γ, ‖F' γ‖ ≤ 1) → F empty = F' empty →
        (sStar + logarithmic B Q d.b ≤ l →
          ∃ e : RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
            (Compact.neighbourhood A' (l / 4)),
            e.exclusions d d' p E E' ∧ ∀ γ, F γ.val = F' (e.collections γ).val) →
        ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F' γ ∂d'.π E' r'‖ ≤
          B * A.card * Real.exp (-c * d.b - v * l) := by
  intro α hα
  obtain ⟨vR, hvR, hres⟩ := hRes α hα
  refine ⟨min (vR / 4) (α / 8), lt_min (by positivity) (by positivity), ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨BR, cR, bR, hBR, hcR, hbR, hrestrict⟩ :=
    hres n hn C P c₀ cPath sStar hC hc₀ hcP 1 one_pos
  obtain ⟨K, hK, hlong⟩ := HistoryMatchedAgreement.long_rate P hα hcR hBR hC
  refine ⟨2 * BR * Real.exp vR + K + 2 * sStar + 2, fun B hB Q => ?_⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = min (vR / 4) (α / 8) := ⟨_, rfl⟩
  rw [← hvdef]
  have hv : 0 < v := hvdef ▸ lt_min (by positivity) (by positivity)
  have hv1 : v ≤ vR / 4 := hvdef ▸ min_le_left _ _
  have hv2 : v ≤ α / 8 := hvdef ▸ min_le_right _ _
  have hexp : 1 ≤ Real.exp vR := Real.one_le_exp hvR.le
  have hBexp : 0 ≤ 2 * BR * Real.exp vR := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hs0 : (0 : ℝ) ≤ sStar := Nat.cast_nonneg _
  have hB0 : 0 < B := by linarith
  have hBR2 : 2 * BR ≤ B := by
    have := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 2 * BR)
    linarith
  obtain ⟨b₁, hmargin⟩ := HistoryMatchedAgreement.margin_eventually Q (s := (sStar : ℝ))
    (δ := 3 / 4 * cR) hB0 hv (by positivity)
  refine ⟨cR / 4, max bR b₁, hB0, by positivity, hbR.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hdb hprop hsm hinc R' hR' _ X' Y' J' _ _ _ _ _ _ d' hbb
    hprop' hsm' hinc' A A' l hA m hcap p henergy E E' hE hE' r hr r' hr' hag F F' hF hF' hF1
    hF1' hempty hmatch
  have hbR' : bR ≤ d.b := (le_max_left _ _).trans hdb
  have hbR'' : bR ≤ d'.b := hbb ▸ hbR'
  have hb1 : 1 ≤ d.b := hbR.trans hbR'
  have hcard : A'.card = A.card := HistoryMatchedAgreement.card_match m
  have hA' : A'.Nonempty := Finset.card_pos.mp (hcard ▸ hA.card_pos)
  have ha0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have res1 := hrestrict R hR X Y J d hbR' hprop hsm hinc
  have res2 := hrestrict R' hR' X' Y' J' d' hbR'' hprop' hsm' hinc'
  -- Coverage: the restriction bound at radius zero, against the exclusion of every history.
  have cover1 : ∀ (E₀ : Set d.Word), MeasurableSet E₀ →
      ‖(∫ γ, F γ ∂d.π E₀ r) - F empty‖ ≤ BR * A.card * Real.exp (-cR * d.b) := by
    intro E₀ h₀
    have h := res1 E₀ Set.univ h₀ MeasurableSet.univ r hr A 0 hA
      (fun g _ => Or.inr (by simp)) F hF hF1
    have hN := (HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hprop hsm
      (E₀ ∪ Set.univ) (h₀.union MeasurableSet.univ)).2.2.2.2.2 r hr
    rw [HistoryMatchedAgreement.integral_univ d E₀ r hN.2.2.1 hN.2.2.2 F] at h
    simpa using h
  have cover2 : ∀ (E₀ : Set d'.Word), MeasurableSet E₀ →
      ‖(∫ γ, F' γ ∂d'.π E₀ r') - F' empty‖ ≤ BR * A.card * Real.exp (-cR * d.b) := by
    intro E₀ h₀
    have h := res2 E₀ Set.univ h₀ MeasurableSet.univ r' hr' A' 0 hA'
      (fun g _ => Or.inr (by simp)) F' hF' hF1'
    have hN := (HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R' hR' X' Y' J' d'
      hprop' hsm' (E₀ ∪ Set.univ) (h₀.union MeasurableSet.univ)).2.2.2.2.2 r' hr'
    rw [HistoryMatchedAgreement.integral_univ d' E₀ r' hN.2.2.1 hN.2.2.2 F'] at h
    simpa [hcard, hbb] using h
  -- Two laws which are both near the empty collection are near each other.
  have both : ∀ (E₀ : Set d.Word) (E₀' : Set d'.Word), MeasurableSet E₀ → MeasurableSet E₀' →
      ‖(∫ γ, F γ ∂d.π E₀ r) - ∫ γ, F' γ ∂d'.π E₀' r'‖ ≤
        2 * BR * A.card * Real.exp (-cR * d.b) := by
    intro E₀ E₀' h₀ h₀'
    have h1 := cover1 E₀ h₀
    have h2 := cover2 E₀' h₀'
    rw [← hempty, norm_sub_rev] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F empty) _).trans ((add_le_add h1 h2).trans
      (le_of_eq ?_))
    ring
  by_cases hl : (sStar : ℝ) + logarithmic B Q d.b ≤ l
  swap
  · refine HistoryMatchedAgreement.short_rate (L := sStar + B * (1 + Real.log d.b) ^ Q) l ha0 hv
      hBR2 hBR (le_of_lt (not_le.mp hl)) ?_ (both E E' hE hE')
    exact hmargin d.b ((le_max_right _ _).trans hdb)
  obtain ⟨e, hexcl, htest⟩ := hmatch hl
  have hs : sStar ≤ l / 2 := by
    have h1 : B ≤ logarithmic B Q d.b := by
      unfold logarithmic
      refine le_mul_of_one_le_right hB0.le (one_le_pow₀ ?_)
      linarith [Real.log_nonneg hb1]
    have h2 : 2 * sStar + 2 ≤ (l : ℝ) := by
      linarith
    have h3 : 2 * sStar + 2 ≤ l := by exact_mod_cast h2
    omega
  have halt := HistoryMatchedAgreement.cap_alternative hprop hprop' m hA hcap
  have hc1 : d.cap = min d.cap d'.cap ∨ l ≤ min d.cap d'.cap := by
    rcases halt with h | ⟨h1, h2⟩ <;> omega
  have hc2 : d'.cap = min d.cap d'.cap ∨ l ≤ min d.cap d'.cap := by
    rcases halt with h | ⟨h1, h2⟩ <;> omega
  have ho := HistoryMatchedAgreement.measurableSet_outside d
    (Compact.neighbourhood A (l / 4)) (min d.cap d'.cap)
  have ho' := HistoryMatchedAgreement.measurableSet_outside d'
    (Compact.neighbourhood A' (l / 4)) (min d.cap d'.cap)
  -- Restriction to the quarter neighbourhood, on both sides.
  have T1 := HistoryMatchedAgreement.restriction_rate l hcR hvR hBR (by linarith) ha0 hv1
    (res1 E _ hE ho r hr A (l / 4) hA
      (fun g hg => HistoryMatchedAgreement.outside_spec hc1 hg) F hF hF1)
  have T3' := res2 E' _ hE' ho' r' hr' A' (l / 4) hA'
    (fun g hg => HistoryMatchedAgreement.outside_spec hc2 hg) F' hF' hF1'
  rw [hcard, hbb] at T3'
  have T3 := HistoryMatchedAgreement.restriction_rate l hcR hvR hBR (by linarith) ha0 hv1 T3'
  -- Comparison of the two restricted laws on the retained space.
  have T2 := hlong d.b A.card l v _ hb1 ha0 hv2 (norm_nonneg _)
    (HistoryMatchedAgreement.compare_restricted hn hC hc₀ hcP hR hR' hprop hsm hprop' hsm'
      henergy hbb hs (Finset.Subset.refl _) (Finset.Subset.refl _) e hE hE' hexcl hr hr' hag
      hF.1 hF1 hF1' htest)
    (both _ _ (hE.union ho) (hE'.union ho'))
  -- The three errors together.
  rw [norm_sub_rev] at T3
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add T1 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add T2 T3))).trans ?_)
  have hsum : 2 * BR * Real.exp vR + K ≤ B := by linarith
  have := mul_le_mul_of_nonneg_right hsum
    (mul_nonneg ha0 (Real.exp_pos (-(cR / 4) * d.b - v * l)).le)
  linear_combination this

/-- l.hist.local/agree across grids, P2:L2176–2180, from u.hist.restrict. -/
theorem HistoryMatchedAgreement.proof_of (hRes : HistoryRestriction.Stmt) :
    HistoryMatchedAgreement.Stmt := by
  intro α hα
  obtain ⟨v, hv, h⟩ := HistoryMatchedAgreement.large_margin hRes α hα
  refine ⟨v, hv, fun n hn C P c₀ cPath sStar hC hc₀ hcP => ?_⟩
  obtain ⟨B₀, hB₀⟩ := h n hn C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨c, b₀, h⟩ := hB₀ B₀ le_rfl 1
  exact ⟨B₀, c, 1, b₀, h⟩

end SigmaModel
