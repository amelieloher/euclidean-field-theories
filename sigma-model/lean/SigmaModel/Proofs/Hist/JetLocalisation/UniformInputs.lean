module

public import SigmaModel.Proofs.Hist.JetLocalisation.Agreement
public import SigmaModel.Proofs.Hist.JetLocalisation.LongTail
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.Balance.Insertion
import all SigmaModel.Proofs.Hist.Insertion.Smallness
import all SigmaModel.Proofs.Hist.JetInsertion.Main

/-! Uniform word, rate and moment inputs for the short tests, P2:L2243–2258. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion Filter
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

structure UniformInputs (d : StepData X Y (Site R R) J n)
    (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar : ℕ) (M₀ β₀ p U c Btail : ℝ) where
  point : ∀ r ∈ d.chart, PointData d C P c₀ cPath α sStar M₀ β₀ r
  smooth : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ
  size : SizeBound d M₀
  setup : ∀ r ∈ d.chart, ∃ S : Setup d, S.r₀ = r
  siteSum : ∀ x : Site R R, ∫ g, siteWeight (d := d) (c₀ / 2) x g
    ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1
  probability : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    IsProbabilityMeasure (d.π E r)
  active : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ᵐ γ ∂d.π E r, d.active E r γ
  moment : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ x, d.moment E r x p ≤ U
  tail : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ (M : ℝ), 0 < M → ∀ (s : ℕ) (x : Site R R),
    d.π E r (hasLongAt d M s x) ≤ ENNReal.ofReal (Btail * Real.exp (-c * d.b * (s / (8 * M))))

/-- The constants are independent of the exclusion sets, directions, and spatial scale. -/
theorem exists_uniformInputs (n : ℕ) (hn : 3 ≤ n) {C c₀ cPath α : ℝ} {P sStar : ℕ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) (hα : 0 < α) :
    ∃ (Bc : ℝ) (Qc : ℕ) (b₀ Bs p U c Btail : ℝ),
      0 < Bc ∧ 1 ≤ b₀ ∧ 0 < Bs ∧ 1 ≤ p ∧
      1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2) ≤ p ∧
      0 < U ∧ 0 < c ∧ 0 < Btail ∧
      ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
      ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        [Fintype J] [LinearOrder J],
      ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
      Nonempty (UniformInputs d C P c₀ cPath α sStar (logarithmic Bc Qc d.b)
        (Bs * Real.exp (-(c₀ / 2) * d.b / 2)) p U c Btail) := by
  obtain ⟨Bc, Qc, bc, hBc, -, hCnt⟩ := HistoryWordCount.proof n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨Bs, bs, hBs, -, hSum⟩ :=
    HistoryWordSum.proof n hn C P c₀ cPath hC hc₀ hcPath 0 (c₀ / 2) le_rfl (by positivity)
  obtain ⟨Bs', bs', hBs', -, hSum'⟩ :=
    HistoryWordSum.proof n hn C P c₀ cPath hC hc₀ hcPath 0 (c₀ / 4) le_rfl (by positivity)
  obtain ⟨BRate, c, br, -, hc, -, hRates⟩ :=
    HistoryBirthRates.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bt, bt, hBt, -, hSumt⟩ :=
    HistoryWordSum.proof n hn C P c₀ cPath hC hc₀ hcPath 0 c le_rfl hc
  let p := max 1 (1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2))
  have hp : 1 ≤ p := le_max_left _ _
  obtain ⟨U, cu, bu, hU, hcu, -, hMom⟩ :=
    HistoryMoments.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath p hp
  obtain ⟨bA, hbA⟩ := eventually_atTop.1
    (threshold Bc Qc (729 * Real.log (HistoryInsertionSmallness.growth C)) Bs hc₀)
  obtain ⟨bA', hbA'⟩ := eventually_atTop.1 (threshold 0 0 0 Bs'
    (show 0 < c₀ / 2 by positivity))
  refine ⟨Bc, Qc, max 1 (max bc (max bs (max bs' (max br (max bt (max bu (max bA bA'))))))),
    Bs, p, U, c, Bt, hBc, le_max_left _ _, hBs, hp, le_max_right _ _, hU, hc, hBt, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hbc, hbs, hbs', hbr, hbt, hbu, hbA₀, hbA₀'⟩ := hb
  let W := (hCnt R hR X Y J d hbc hd hs).2
  have hsm (g : d.Word) (hg : g.IsHistory d.cap) := (W g hg).2.2.1
  have hM : 0 ≤ logarithmic Bc Qc d.b :=
    mul_nonneg hBc.le (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hb1)) _)
  have hInv := HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs
  have hN E hE :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE
  have hβ : 0 ≤ Bs * Real.exp (-(c₀ / 2) * d.b / 2) :=
    mul_nonneg hBs.le (Real.exp_nonneg _)
  have hβ' : 0 ≤ Bs' * Real.exp (-(c₀ / 4) * d.b / 2) :=
    mul_nonneg hBs'.le (Real.exp_nonneg _)
  have hsite (x : Site R R) := siteWeight_integral_le (d := d) (c₀ := c₀ / 2) hβ' x
    (by simpa only [show c₀ / 2 / 2 = c₀ / 4 by ring] using hSum' R hR X Y J d hbs' hd hs x)
  have hsmall' : Bs' * Real.exp (-(c₀ / 4) * d.b / 2) ≤ 1 := by
    convert (hbA' d.b hbA₀').2 using 3
    ring
  refine ⟨{
    point := fun r hr => ⟨hd, hs, hi, hα.le, hr, hInv.1 r hr,
      historyReference_finite hd.normalized,
      fun g hg k I v hk hv => (W g hg).2.2.2 r k I v hk hv,
      fun x => siteWeight_integral_le hβ x (hSum R hR X Y J d hbs hd hs x),
      (hbA d.b hbA₀).1, (hbA d.b hbA₀).2, hβ⟩
    smooth := hsm
    size := fun g hg => (W g hg).2.1
    setup := fun r hr => exists_setup hd hs hsm
      (jetAt_ext_locW hsm hM fun g hg => (W g hg).2.2.2) hInv.2.1 hr
    siteSum := fun x => (hsite x).trans hsmall'
    probability := fun E hE r hr => ((hN E hE).2.2.2.2.2 r hr).2.2.1
    active := fun E hE r hr => ((hN E hE).2.2.2.2.2 r hr).2.2.2
    moment := ?_
    tail := ?_ }⟩
  · intro E hE r hr x
    exact (hMom R hR X Y J d hbu hd hs hi E hE r hr x).trans
      (mul_le_of_le_one_right hU.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcu.le) (zero_le_one.trans hb1))))
  · intro E hE r hr M hM s x
    have := ((hN E hE).2.2.2.2.2 r hr).2.2.1
    have hR' := (hRates R hR X Y J d hbr hd hs hi E hE r hr).1
    have hbal := HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc₀ hcPath
      R hR X Y J d hd hs E hE r hr
    have hsum := hSumt R hR X Y J d hbt hd hs x
    simp only [zero_mul, add_zero] at hsum
    have hsum' := hsum.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hBt.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hc.le) (zero_le_one.trans hb1)) two_pos.le))))
    have h := hasLongAt_measure_le (d := d) (E := E) (r := r)
      s x hM hc.le (zero_le_one.trans hb1)
      (fun γ g => by simpa only [neg_mul] using (hR' γ g).2) (fun F hF => by
        convert hbal F hF using 1
        refine lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_
        cases γ j <;> rfl) hsum'
    rwa [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm] at h

end SigmaModel.HistoryJetLocalisation

