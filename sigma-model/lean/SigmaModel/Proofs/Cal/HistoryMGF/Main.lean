module

public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Proofs.Cal.HistoryMGF.Estimate
public import SigmaModel.Proofs.Cal.HistoryMGF.LogMoment
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.Oscillation.Estimate
public import SigmaModel.Proofs.Hist.WordCount.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! # CalHistoryMGF (P2:L4756–4771)

The inverse oscillation bound is applied on the whole grid with zero spatial exponent.
The insertion rate absorbs the exponential tilt and one factor of the footprint size.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist HistoryInverseEnergy CalHistoryMGF

theorem CalHistoryMGF.proof : CalHistoryMGF.Stmt := by
  classical
  intro n hn C P c₀ cPath α sStar hC hc₀ hcPath hα
  obtain ⟨bExist, hbExist, hexist⟩ :=
    HistoryInverseExists.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨bOsc, _, hosc⟩ :=
    HistoryInverseOscillation.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨_, c, bRate, _, hc, _, hrate⟩ :=
    HistoryBirthRates.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨D, bSum, hD, _, hsum⟩ :=
    HistoryWordSum.proof n hn C P c₀ cPath hC hc₀ hcPath 0 c le_rfl hc
  obtain ⟨K, Q, bCount, _, _, hcount⟩ :=
    HistoryWordCount.proof n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨bPoly, hpoly⟩ :=
    HistoryRestriction.eventually_polylog_le K Q (ε := c / 2) (by positivity)
  refine ⟨max bExist (max bOsc (max bRate (max bSum (max bCount bPoly)))),
    hbExist.trans (le_max_left _ _), ?_⟩
  intro diam mult
  let W : ℝ := D * ((2 * diam + 1 : ℕ) ^ 2 : ℕ)
  refine ⟨1 + 4 * mult * W, (2 * (mult + 1 : ℝ))⁻¹, by positivity, by positivity, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs hi v hv m A hA hmult f hf
  simp only [max_le_iff] at hb
  obtain ⟨hbE, hbO, hbR, hbS, hbC, hbP⟩ := hb
  have hb₀ : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  have hrate' := (hrate R hR X Y J d hbR hp hs hi ∅ MeasurableSet.empty v hv).1
  have hsize := (hcount R hR X Y J d hbC hp hs).2
  have hwindow : WindowRateBounds d ∅ v A mult c := by
    refine ⟨fun γ g => (hrate' γ g).2, ?_, hmult⟩
    intro g hg
    have hs' := (hsize g hg).2.1
    push_cast at hs'
    have hs₀ : (g.sites.card : ℝ) ≤ logarithmic K Q d.b * g.1.count := by
      linarith only [hs', Nat.cast_nonneg (α := ℝ) (setDiameter g.sites)]
    calc
      _ ≤ (c / 2 * d.b) * g.1.count :=
        hs₀.trans (mul_le_mul_of_nonneg_right (hpoly d.b hbP) (Nat.cast_nonneg _))
      _ = _ := by ring
  have hreg := HistBalance.regular_of_rules hp hs
  have hnorm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J
    d hp hs ∅ MeasurableSet.empty
  have hH : Context d ∅ v := by
    refine balanceContext hreg MeasurableSet.empty (hnorm.2.2.2.2.2 v hv).2.2.1 fun γ g => ?_
    refine (hrate' γ g).2.trans (Real.exp_le_one_iff.mpr ?_)
    have hnonneg : 0 ≤ 2 * c * d.b * (g.1.count : ℝ) := by positivity
    linarith only [hnonneg]
  have := hH.probability
  have := hH.finite
  have hI : (∫ g, windowEnvelope d c A g ∂wordMeasure d) ≤ W * m := by
    refine windowEnvelope_integral_le hc.le hb₀ hD.le hA (fun x => ?_)
    have h := hsum R hR X Y J d hbS hp hs x
    calc
      _ ≤ ENNReal.ofReal (D * Real.exp (-c * d.b / 2)) := by
        simpa [wordMeasure] using h
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hexp : Real.exp (-c * d.b / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hcb := mul_nonneg hc.le hb₀
          linarith)
        simpa using mul_le_mul_of_nonneg_left hexp hD.le)
  let F (γ : d.Collection) : ℝ := ∑ a, f a γ
  let Fc (γ : d.Collection) : ℂ := F γ
  have hF : Measurable F := measurable_windowSum (fun a => (hf a).1)
  have hbound (γ : d.Collection) : |F γ| ≤ m :=
    windowSum_abs_le f (fun a => (hf a).2) γ
  have hFc : Measurable Fc := Complex.measurable_ofReal.comp hF
  have hFcB : boundedTest Fc :=
    ⟨m, Nat.cast_nonneg _, fun γ => by simpa [Fc, Real.norm_eq_abs] using hbound γ⟩
  obtain ⟨G, hG, _⟩ :=
    (hexist R hR X Y J d hbE hp hs hi ∅ MeasurableSet.empty).1 v hv Fc hFc hFcB
  have hFdiff (γ : d.Collection) (g : d.Word) (hg : d.admits ∅ v γ g) :
      |F (Collection.insert γ g) - F γ| ≤ 2 * windowCount A g.sites :=
    windowSum_insert_le (fun a => (hf a).1) (fun a => (hf a).2) hg
  have hGdiff (γ : d.Collection) (g : d.Word) (hg : d.admits ∅ v γ g) :
      ‖edgeDiff G γ g‖ ≤ 4 * mult * g.sites.card := by
    have hA₀ : (Finset.univ : Finset (Site R R)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    have hF₀ (η : d.Collection) (w : d.Word) (hw : d.admits ∅ v η w) :
        ‖d.delta ∅ v Fc η w‖ ≤ (2 * mult) * coverWeight d Finset.univ 0 w := by
      rw [StepData.delta, ite_eq_left hw, coverWeight_zero]
      simp only [Fc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hcard := windowCount_le_mul (D := w.sites) hmult
      calc
        _ ≤ 2 * (windowCount A w.sites : ℝ) := hFdiff η w hw
        _ ≤ 2 * ((mult : ℝ) * w.sites.card) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
        _ = _ := by ring
    have hG₀ := hosc R hR X Y J d hbO hp hs hi ∅ MeasurableSet.empty v hv Fc G hFc hFcB hG
      0 (2 * mult) Finset.univ le_rfl (by positivity) (by positivity) hA₀ hF₀ γ g hg
    rw [StepData.delta, ite_eq_left hg, coverWeight_zero] at hG₀
    simpa only [edgeDiff, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hG₀
  dsimp only
  intro t ht
  have hFb : BoundedMeasurable F := ⟨hF, m, fun γ => by simpa [Real.norm_eq_abs] using hbound γ⟩
  have hcov (s : ℝ) (hs' : |s| ≤ (2 * (mult + 1 : ℝ))⁻¹) :
      |∫ γ, (F γ - ∫ η, F η ∂d.π ∅ v) * Real.exp (s * F γ) ∂d.π ∅ v| ≤
        (8 * mult * (W * m)) * |s| * ProbabilityTheory.mgf F (d.π ∅ v) s := by
    have h := tilted_covariance_le hH hreg MeasurableSet.empty hwindow hc.le hb₀ hFb
      hG hFdiff hGdiff hI hs'
    convert h using 1
    unfold ProbabilityTheory.mgf
    ring
  refine (log_centered_le_of_covariance hF hbound hcov ht).trans ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have htsq := sq_nonneg t
  nlinarith only [mul_nonneg hm htsq]

end SigmaModel

