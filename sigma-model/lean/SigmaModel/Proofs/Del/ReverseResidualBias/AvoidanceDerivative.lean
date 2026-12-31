module

public import SigmaModel.Proofs.Del.ReverseResidualBias.ScoreWeights
public import SigmaModel.Proofs.Hist.ScoreCovariance.Identity
public import SigmaModel.Proofs.Hist.ScoreCovariance.Covariance
public import SigmaModel.Proofs.Hist.LocalAgreement.Absence
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Proofs.Hist.MatchedIncrement.Retained

/-!
# Localized derivative of a history probability

P2:L3825 and P2:L3833–3836. For a test depending only on the history the
direct derivative vanishes. Exponential localization of its deletion
differences bounds the score term in the derivative.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The change of a history expectation for a fixed test is the covariance with
the real history score. -/
theorem jet_fixed_history_mean (p : StepData X Y (Site R R) J n)
    (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    {F : p.Collection → ℂ} (hF : Measurable F) (hbF : boundedTest F)
    {r : State X Y n} (hr : r ∈ p.chart) (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    complexJet (fun s => ∫ γ, F γ ∂p.π ∅ s) r ![z] ![v] =
      histCov (p.π ∅ r) (fun γ => (p.score ∅ r z v γ : ℂ)) F := by
  have hZ (r : State X Y n) (z : X ⊕ Y) (v : Amb n) (γ : p.Collection) :
      complexJet (fun _ : State X Y n => F γ) r ![z] ![v] = 0 := by
    have he : normalizedExtension (fun _ : Config (X ⊕ Y) n => F γ) =ᶠ[
        𝓝 (Bg.ambientConfig (joinState r))] fun _ => F γ := by
      filter_upwards [HistoryPartitionSmooth.isOpen_nonzero.mem_nhds
        (show Bg.ambientConfig (joinState r) ∈ HistoryPartitionSmooth.nonzero X Y n from
          fun x => CompactLocalCentres.spin_ne_zero (joinState r x))] with w hw
      unfold normalizedExtension
      rw [dite_eq_left (show ∀ x, w x ≠ 0 from hw)]
    unfold complexJet jet
    rw [iteratedFDeriv_one_apply]
    change (fderiv ℝ (normalizedExtension (fun _ : Config (X ⊕ Y) n => F γ))
      (Bg.ambientConfig (joinState r))) _ = _
    rw [he.fderiv_eq]
    simp
  have hsm (γ : p.Collection) : ContDiffOn ℝ 1
      (normalizedExtension (fun _ : Config (X ⊕ Y) n => F γ))
        (ambientChart (splitState ⁻¹' p.chart)) := by
    refine (contDiffOn_const (c := F γ)).congr ?_
    intro w hw
    unfold normalizedExtension
    rw [dite_eq_left hw.1]
  obtain ⟨M, hM₀, hM⟩ := hbF
  have h := HistoryScoreIdentity.proof n hn C P c₀ cPath hp.positive.1 hp.positive.2.2.1
    hp.positive.2.2.2 R hR X Y J p hp hs ∅ MeasurableSet.empty (fun s => F s.2)
    (hF.comp measurable_snd) hsm (fun _ _ _ => ⟨M, hM₀, fun s _ γ x w _ => by
      simpa only [hZ, norm_zero, add_zero] using hM γ⟩) r hr z v hv
  simpa only [hZ, integral_zero, zero_add] using h

/-- Deletion decay of a fixed test gives decay of the derivative of its history average. -/
theorem fixed_history_mean_jet_sq_le (p : StepData X Y (Site R R) J n)
    (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    {F : p.Collection → ℂ} (hF : Measurable F) (hbF : boundedTest F)
    {r : State X Y n} (hr : r ∈ p.chart) [IsFiniteMeasure (p.π ∅ r)]
    (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) {B c u ρ K N : ℝ}
    (hρ : 0 ≤ ρ) (hρu : ρ ≤ u) (hB : 0 ≤ B) (hc : 0 ≤ c) (o : Site R R)
    (hmom : ∀ x, p.moment ∅ r x 1 ≤ B)
    (hsum : ∑ x, Real.exp (-ρ * siteDist o x) ≤ N)
    (hdel : ∀ᵐ γ ∂p.π ∅ r, ∀ j w, γ j = .inr w →
      w.sites.Nonempty ∧ ‖F γ - F (Collection.erase γ j)‖ ≤
        K * Real.exp (-ρ * setDistance {o} w.sites))
    (hsc : ‖histCov (p.π ∅ r) (fun γ => (p.score ∅ r z v γ : ℂ)) F‖ ^ 2 ≤
      c * p.form ∅ r (spatialWeight p (p.blockOf z) u) F) :
    ‖complexJet (fun s => ∫ γ, F γ ∂p.π ∅ s) r ![z] ![v]‖ ^ 2 ≤
      c * (K ^ 2 * Real.exp (-ρ * siteDist o (p.blockOf z)) * (B * N)) := by
  rw [jet_fixed_history_mean p hn hR hp hs hF hbF hr z v hv]
  obtain ⟨M', -, hM'⟩ := hbF
  exact hsc.trans (mul_le_mul_of_nonneg_left
    (localized_deletion_form p r hρ hρu hB o _ hF hM' hmom hsum hdel) hc)

open HistoryLogIncrement (absence)
open HistoryLocalAgreement (meeting meetingWords)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem absence_erase_eq (p : StepData X Y (Site R R) J n)
    (A : Finset (Site R R)) {γ : p.Collection} {j : J} {w : p.Word}
    (hj : γ j = .inr w) (hw : ¬ (w.sites ∩ A).Nonempty) :
    absence p A γ = absence p A (Collection.erase γ j) := by
  classical
  have hm : γ ∈ meeting p A ↔ Collection.erase γ j ∈ meeting p A := by
    change (∃ k, _) ↔ (∃ k, _)
    constructor
    · rintro ⟨k,hk⟩
      have hkj : k ≠ j := by
        intro hkj
        subst k
        rw [hj] at hk
        exact hw hk
      refine ⟨k, ?_⟩
      rwa [show Collection.erase γ j k = γ k from Function.update_of_ne hkj _ _]
    · rintro ⟨k,hk⟩
      have hkj : k ≠ j := by
        intro hkj
        subst k
        rw [show Collection.erase γ j j = Sum.inl () from Function.update_self _ _ _] at hk
        exact hk
      refine ⟨k, ?_⟩
      rwa [show Collection.erase γ j k = γ k from Function.update_of_ne hkj _ _] at hk
  unfold absence
  by_cases ha : γ ∈ meeting p A
  · have h₁ : γ ∉ (meeting p A)ᶜ := fun h => h ha
    have h₂ : Collection.erase γ j ∉ (meeting p A)ᶜ := fun h => h (hm.mp ha)
    rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂]
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (mt hm.mpr ha)]

omit [NeZero R] in
private theorem near_setDistance {o x : Site R R} {A : Finset (Site R R)} (hx : x ∈ A) :
    setDistance {o} A ≤ siteDist o x := by
  classical
  have hox : (o,x) ∈ ({o} : Finset (Site R R)) ×ˢ A :=
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx⟩
  unfold setDistance
  rw [dite_eq_left ⟨(o,x), hox⟩]
  exact Finset.inf'_le (fun xy => siteDist xy.1 xy.2) hox

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- Deleting an avoiding word leaves the avoidance test fixed. For all other
words the bounded jump is paid for within the radius of the avoidance set. -/
theorem absence_deletion_bound (p : StepData X Y (Site R R) J n)
    {A : Finset (Site R R)} {o : Site R R} {radius : ℕ}
    (hA : ∀ x ∈ A, siteDist o x ≤ radius) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : p.Collection} {j : J} {w : p.Word} (hj : γ j = .inr w) :
    ‖(absence p A γ : ℂ) - (absence p A (Collection.erase γ j) : ℂ)‖ ≤
      2 * Real.exp (ρ * radius) * Real.exp (-ρ * setDistance {o} w.sites) := by
  by_cases hn : (w.sites ∩ A).Nonempty
  swap
  · rw [absence_erase_eq p A hj hn, sub_self, norm_zero]
    positivity
  obtain ⟨y, hy⟩ := hn
  have hd := (near_setDistance (o := o) (Finset.mem_inter.mp hy).1).trans
    (hA y (Finset.mem_inter.mp hy).2)
  have hbound (η : p.Collection) : ‖(absence p A η : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact HistoryLogIncrement.absence_bound p A η
  have hsize := (norm_sub_le (absence p A γ : ℂ) (absence p A (Collection.erase γ j) : ℂ)).trans
    (add_le_add (hbound γ) (hbound (Collection.erase γ j)))
  refine hsize.trans ((show (1 + 1 : ℝ) = 2 by norm_num).le.trans ?_)
  rw [mul_assoc, ← Real.exp_add]
  have hd' : (setDistance {o} w.sites : ℝ) ≤ radius := by exact_mod_cast hd
  have he : 1 ≤ Real.exp (ρ * radius + -ρ * setDistance {o} w.sites) :=
    Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hd' hρ])
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq' (mul_one _)

/-- The expectation of the avoidance indicator has first jets decaying away
from the avoidance set. This is the score term used in P2:L3833–3835. -/
theorem absence_mean_jet_decay (n : ℕ) (hn : 3 ≤ n) {α C c₀ cPath : ℝ}
    (hα : 0 < α) (hC : 1 ≤ C) (hc : 0 < c₀) (hP : 0 < cPath) (P s₀ : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ (radius : ℕ), ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ (p : StepData X Y (Site R R) J n), H ≤ p.b →
      RuleProperties p C P c₀ cPath → RuleSmooth p C P → Incoming p C P α s₀ →
    ∀ (r : State X Y n), r ∈ p.chart → ∀ (A : Finset (Site R R)) (o : Site R R),
      (∀ x ∈ A, siteDist o x ≤ radius) →
    ∀ (z : X ⊕ Y) (v : Amb n), ‖v‖ ≤ 1 →
      ‖complexJet (fun s => ∫ γ, (absence p A γ : ℂ) ∂p.π ∅ s) r ![z] ![v]‖ ^ 2 ≤
        K * Real.exp (-ρ * siteDist o (p.blockOf z)) := by
  let ρ := α / 16
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨B₁, c₁, H₁, hB₁, hc₁, hH₁, hmoment⟩ :=
    HistoryMoments.proof n hn α hα C P c₀ cPath s₀ hC hc hP 1 le_rfl
  obtain ⟨B₂, c₂, H₂, hB₂, hc₂, hH₂, hscore⟩ :=
    HistoryScoreCovariance.proof n hn α hα C P c₀ cPath s₀ hC hc hP
  obtain ⟨N, hN, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hρ
  refine ⟨ρ, hρ, max H₁ H₂, hH₁.trans (le_max_left _ _), fun radius =>
    ⟨B₂ * (2 * Real.exp (ρ * radius)) ^ 2 * (B₁ * N), by positivity, ?_⟩⟩
  intro R _ hR X Y J _ _ _ _ _ _ p hb hp hs hi r hr A o hA z v hv
  have h1 := hmoment R hR X Y J p ((le_max_left _ _).trans hb) hp hs hi ∅
    MeasurableSet.empty r hr
  have h2 := hscore R hR X Y J p ((le_max_right _ _).trans hb) hp hs hi ∅
    MeasurableSet.empty r hr z v hv ρ hρ.le le_rfl
  have hnrm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc hP R hR
    X Y J p hp hs ∅ MeasurableSet.empty
  have := (hnrm.2.2.2.2.2 r hr).2.2.1
  have hactive := (hnrm.2.2.2.2.2 r hr).2.2.2
  have hF := (HistoryLogIncrement.localTest_absence p A).1
  have hbF : boundedTest (fun γ => (absence p A γ : ℂ)) :=
    ⟨1, zero_le_one, fun γ => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact HistoryLogIncrement.absence_bound p A γ⟩
  have hb' : 0 ≤ p.b := zero_le_one.trans (hH₁.trans ((le_max_left _ _).trans hb))
  have henc {d : ℝ} (hd : 0 ≤ d) : Real.exp (-d * p.b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hb')
  have h1' (x : Site R R) : p.moment ∅ r x 1 ≤ B₁ :=
    (h1 x).trans ((mul_le_mul_of_nonneg_left (henc hc₁.le) hB₁.le).trans_eq (mul_one _))
  have hdel : ∀ᵐ γ ∂p.π ∅ r, ∀ j w, γ j = .inr w →
      w.sites.Nonempty ∧
        ‖(absence p A γ : ℂ) - (absence p A (Collection.erase γ j) : ℂ)‖ ≤
        2 * Real.exp (ρ * radius) * Real.exp (-ρ * setDistance {o} w.sites) := by
    filter_upwards [hactive] with γ hγ j w hj
    exact ⟨HistoryMatchedIncrement.sites_nonempty p hp (hγ.2.1.1 j w hj).1,
      absence_deletion_bound p hA hρ.le hj⟩
  refine (fixed_history_mean_jet_sq_le p hn hR hp hs hF hbF hr z v hv hρ.le le_rfl
    hB₁.le (by positivity) o h1' (hsum R o) hdel (h2 _ hF hbF)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (henc hc₂.le) hB₂.le).trans_eq (mul_one _))
    (by positivity)).trans_eq ?_
  ring

/-- The avoidance probability on the history chart is the ratio of two
smooth partition functions. -/
theorem smooth_absence_mean (p : StepData X Y (Site R R) J n)
    (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P) (A : Finset (Site R R)) :
    SmoothOn (fun r => ∫ γ, absence p A γ ∂p.π ∅ r) p.chart := by
  obtain ⟨hC, -, hc, hcp⟩ := hp.positive
  let E := meetingWords p A
  have hE : MeasurableSet E := HistoryLocalAgreement.measurableSet_meetingWords p A
  have hN := HistoryNormalisation.proof n hn C P c₀ cPath hC hc hcp
    R hR X Y J p hp hs ∅ MeasurableSet.empty
  have hS := (HistoryPartitionSmooth.proof n hn C P c₀ cPath hC hc hcp
    R hR X Y J p hp hs).1
  have hpos (r : State X Y n) (hr : r ∈ p.chart) : 0 < p.Z ∅ r :=
    zero_lt_one.trans_le (hN.2.2.2.2.2 r hr).2.1
  unfold SmoothOn
  refine ((hS E hE).1.div (hS ∅ MeasurableSet.empty).1 ?_).congr ?_
  · rintro w ⟨hw, hwr⟩
    unfold normalizedExtension
    rw [dite_eq_left hw]
    exact (hpos _ hwr).ne'
  · rintro w ⟨hw, hwr⟩
    simp only [Pi.div_apply, normalizedExtension, dite_eq_left hw, Function.comp_apply]
    set r := splitState (fun x => unitSpin (w x) (hw x))
    have he := HistoryLogIncrement.absence_eq_div p ∅ r A
      (hN.2.2.1.comp (measurable_const.prodMk measurable_id))
      (hN.2.2.2.2.1 r hwr) (hpos r hwr)
    simpa only [Set.empty_union] using he

end SigmaModel.DelReverseResidualBias
