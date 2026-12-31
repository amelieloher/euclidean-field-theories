module

public import SigmaModel.Proofs.Hist.JetLocalisation.FactorRate
public import SigmaModel.Proofs.Hist.JetLocalisation.SquareRate
public import SigmaModel.Proofs.Hist.JetLocalisation.ShortTest
public import SigmaModel.Statements.Hist.Log
import SigmaModel.Proofs.Hist.JetLocalisation.Measurable
import SigmaModel.Proofs.Hist.JetInsertion.Main

/-!
# `HistoryJetLocalisation`

Localisation and agreement of the short test, P2:L2243–2275, and its factorisation
over two separated sets of derivative labels, P2:L2278–2282.
-/

public section

namespace SigmaModel

open Hist Compact MeasureTheory Filter HistoryInsertionSmallness HistoryJetLocalisation

/-- One logarithmic cutoff works for the short test, its agreement and its factorisation. -/
theorem HistoryJetLocalisation.proof : HistoryJetLocalisation.Stmt := by
  intro α hα
  let rate := spatialRate α
  have hv : 0 < rate := div_pos hα (by norm_num)
  refine ⟨rate, hv, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bc, Qc, bU, Bs, p, U, c, Bt, hBc', hbU, _, hp1, hpΛ, hU₀, hc, hBt, hU⟩ :=
    exists_uniformInputs n hn hC hc₀ hcPath hα (P := P) (sStar := sStar)
  obtain ⟨K, hK, hvol⟩ := HistLog.square_exp hv
  obtain ⟨bI, hbI, hTest⟩ :=
    HistoryJetInsertion.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  let BA := deletionPrefactor C K +
    6 * testConst C * Real.exp (2 * rate * smallScale sStar)
  let BF := factorPrefactor C K α sStar
  let BL := squarePrefactor C U K Bt α sStar
  let B := max 1 (max Bc (max (jetGrowth C) (max (3 * testConst C) (max BA (max BF BL)))))
  let Q := max Qc (18 * (P + 1))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hQ : 1 ≤ Q := (by omega : 1 ≤ 18 * (P + 1)).trans (le_max_right _ _)
  have hB' : Bc ≤ B ∧ jetGrowth C ≤ B ∧ 3 * testConst C ≤ B ∧
      BA ≤ B ∧ BF ≤ B ∧ BL ≤ B := by
    unfold B
    exact ⟨le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))⟩
  let c' := min (c₀ / 32) (c / 8)
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  obtain ⟨bS, hbS⟩ := eventually_atTop.1
    (short_scale_eventually B Q hB hQ hv hc' (jetGrowth C))
  refine ⟨B, Q, max bU (max bI bS), hB, hQ, hbU.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr m I w hI hw s hs'
  obtain ⟨hbu, hbi, hbs⟩ := max_le_iff.mp hb |>.imp_right max_le_iff.mp
  obtain ⟨D⟩ := hU R hR X Y J d hbu hd hs hi
  obtain ⟨S, rfl⟩ := D.setup r hr
  let M := logarithmic B Q d.b
  obtain ⟨hM, hg, hrate⟩ := hbS d.b hbs
  have hb₁ := hd.positive.2.1
  have hb₀ := zero_le_one.trans hb₁
  have hsize : SizeBound d M := fun g h =>
    (D.size g h).trans (mul_le_mul_of_nonneg_right
      (logarithmic_mono hBc'.le hB'.1 (le_max_left _ _) hb₁) (Nat.cast_nonneg _))
  have hrate₁ := hrate.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left (c₀ / 32) (c / 8)) hb₀) hM.le)
  have hrate₂ := hrate.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right (c₀ / 32) (c / 8)) hb₀) hM.le)
  have hf := (hTest R hR X Y J d hbi hd hs hi E hE S.r₀ hr m I w hI hw).1
  have hf' : Measurable (shortInsertionTest d E S.r₀ M s I w) :=
    measurable_shortInsertionTest hd hs hE
      (hTest R hR X Y J d hbi hd hs hi _ (hE.union measurableSet_shortHistory.compl)
        S.r₀ hr m I w hI hw).1
  dsimp only
  refine ⟨hf', shortInsertionTest_localRestriction d E S.r₀ M s I w, ?_, ?_, ?_, ?_⟩
  · intro γ
    have hp := D.point S.r₀ hr
    refine (shortInsertionTest_le hp hM hI hw γ).trans ?_
    have hlog := Real.log_nonneg (one_le_growth hC)
    have hT := testConst_nonneg (zero_le_one.trans hC)
    have hJ : (729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) ≤ B := by
      refine le_trans ?_ hB'.2.1
      unfold jetGrowth
      linarith
    exact prefactor_mono (mul_nonneg (by norm_num) hT) hB'.2.2.1 hb₁
      ((by omega : 9 * (P + 1) ≤ 18 * (P + 1)).trans (le_max_right _ _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _)) hM.le)
  · have h := short_integral_rate S D hr hM hsize hE hI hw hs' hf hf' hα hg hrate₁ hrate₂
      hp1 hpΛ hU₀.le hBt.le hK.le hvol
    have hL : 0 ≤ BL := by
      have hk := deletionPrefactor_nonneg hC hK.le
      have ht := testConst_nonneg (zero_le_one.trans hC)
      unfold BL squarePrefactor fourthPrefactor
      positivity
    have hBL : BL ≤ B ^ 2 := hB'.2.2.2.2.2.trans (by nlinarith)
    refine h.trans ((prefactor_mono hL hBL hb₁
      (show 36 * (P + 1) ≤ 2 * Q from by unfold Q; omega) le_rfl).trans_eq ?_)
    rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm Q 2, ← Real.exp_nat_mul]
    push_cast
    unfold rate
    ring_nf
  · intro r' hr' ha γ hγ
    obtain ⟨S', rfl⟩ := D.setup r' hr'
    let H : ShortAgreement d C P c₀ cPath α sStar M _ _ s S.r₀ S'.r₀ I w γ :=
      ⟨D.point S.r₀ hr, hr', (D.point S'.r₀ hr').drop, hM, hsize, D.smooth, ha, hI, hw, hγ⟩
    have he := short_agreement_rate S S' H (D.point S'.r₀ hr') hE hs' hα hg hK.le hvol
    have hBA : 0 ≤ BA := by
      have hk := deletionPrefactor_nonneg hC hK.le
      have ht := testConst_nonneg (zero_le_one.trans hC)
      unfold BA
      positivity
    exact he.trans (prefactor_mono hBA hB'.2.2.2.1 hb₁
      ((by omega : 11 * (P + 1) ≤ 18 * (P + 1)).trans (le_max_right _ _)) le_rfl)
  · intro A D' hA hD hdis hcover hsep γ hγ
    let H : ShortSeparation d C P c₀ cPath α sStar M _ _ s S.r₀ I w A D' γ :=
      ⟨⟨hd, hsize, hs', hcover, hsep, hγ⟩, D.point S.r₀ hr, hM, hI, hw, hdis⟩
    have hf := short_factorisation_rate H hA hD hE hα hg hK.le hvol
    have hBF : 0 ≤ BF := by
      have hk := deletionPrefactor_nonneg hC hK.le
      have ht := testConst_nonneg (zero_le_one.trans hC)
      unfold BF factorPrefactor
      exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _)) hk)
        (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) ht) (sq_nonneg _)) (Real.exp_nonneg _))
    exact hf.trans (prefactor_mono hBF hB'.2.2.2.2.1 hb₁ (le_max_right _ _) le_rfl)

end SigmaModel
