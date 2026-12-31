module

public import SigmaModel.Proofs.Hist.InverseEnergy.Coercivity
public import SigmaModel.Proofs.Hist.InverseEnergy.Variance
public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.Balance.Insertion
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.RateRows.Proof

/-! # HistoryInverseEnergy (P2:L2005–2008, P2:L2089–2108) -/

public section

open MeasureTheory

namespace SigmaModel

open Hist Compact HistoryInverseEnergy
open HistoryInverseOscillation (insertionAllowed)

theorem HistoryInverseEnergy.proof : HistoryInverseEnergy.Stmt := by
  classical
  have hRows := HistoryRateRows.proof_of HistoryBirthRates.proof HistoryWordSum.proof
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨_, c, bRate, _, hc, hbRate, hRate⟩ :=
    HistoryBirthRates.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨bRow, _, hRow⟩ := hRows n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max bRate bRow, hbRate.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hRules hSmooth hIncoming E hE r hr F G hFm hFb hG
  have hb₁ := (le_max_left bRate bRow).trans hb
  have hb₂ := (le_max_right bRate bRow).trans hb
  obtain ⟨hbound, hmeas, _⟩ := hRate R hR X Y J d hb₁ hRules hSmooth hIncoming E hE r hr
  obtain ⟨_, _, _, _, _, hnormal⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hRules hSmooth E hE
  obtain ⟨_, _, hprob, hact⟩ := hnormal r hr
  obtain ⟨hcomm, hbilin⟩ :=
    HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d
      hRules hSmooth E hE r hr
  have hPalm := HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d
    hRules hSmooth E hE r hr
  have H : Context d E r := by
    refine ⟨wordMeasure_finite (fun j => (hRules.normalized j).1), hprob, hact,
      ⟨hmeas, 1, ?_⟩, hcomm, ?_⟩
    · intro ⟨γ, g⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound γ g).1]
      exact (hbound γ g).2.trans (Real.exp_le_one_iff.mpr (by
        have hd : 0 ≤ d.b := by linarith
        have hc' : 0 ≤ 2 * c := by positivity
        have hk : (0 : ℝ) ≤ g.1.count := by positivity
        nlinarith only [mul_nonneg (mul_nonneg hc' hd) hk]))
    · intro f hf
      refine Eq.trans ?_ (hPalm f hf)
      apply lintegral_congr_ae
      filter_upwards with γ
      unfold deletionSum
      apply Finset.sum_congr rfl
      intro j _
      cases γ j <;> rfl
  let o : Site R R := (0, 0)
  have hf := BoundedMeasurable.of_test hFm hFb
  have hrows := hRow R hR X Y J d hb₂ hRules hSmooth hIncoming E hE r hr
  have hcol γ g (had : insertionAllowed d E r γ g) :
      (∫ h, |rateDiff d E r γ g h| * wordCard h ∂wordMeasure d) ≤ wordCard g / 2 := by
    have h := hrows γ g had 0 (le_refl _) (by positivity) (coverWeight d {o} 0)
      (Or.inl ⟨{o}, Finset.singleton_nonempty _, rfl⟩)
    simpa only [rateDiff, coverWeight, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, wordCard] using h
  have hw x u (hu : 0 ≤ u) (hu' : u ≤ α / 16) :
      d.form E r (spatialWeight d x u) G ≤ 4 * d.form E r (spatialWeight d x u) F := by
    apply inverse_form_bound H (fun j => ⟨(hRules.moving j).1, (hRules.locality j).1⟩)
      x u ?_ hcol hf hG
    intro γ g had
    exact hrows γ g had u hu hu' _ (Or.inr ⟨x, rfl⟩)
  refine ⟨hw, variance_bound H hf hG ?_ ?_⟩
  · intro Q hQ
    exact (hbilin G Q hG.1 hQ.measurable hG.2.1 hQ.boundedTest).2.2.2
  · have hz : spatialWeight d o 0 = fun _ => 1 := by
      funext g
      simp [spatialWeight]
    simpa only [hz] using hw o 0 (le_refl _) (by positivity)

end SigmaModel
