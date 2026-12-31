module

public import SigmaModel.Statements.Gap.PathParts
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# Mass one and measurability of the terminal law, for `GapTerminalPathLaw` (P2:L6217–6224)

The terminal law of a chain is the first marginal of the history law of its terminal step, so it
is a probability measure; its density is a Borel function.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapTerminalPathLaw

open Gap Compact Hist Stiff Del HistEndKernels SigmaModel.CompactLaws

/-- The input of a history step has mass one. -/
private theorem input_univ {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) : d.input Set.univ = 1 := by
  have h0 : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ ≠ 0 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    intro h
    have hm : AEMeasurable (fun r => ENNReal.ofReal (d.inWeight r)) d.area :=
      hp.normalizer.1.aemeasurable.ennreal_ofReal
    rw [lintegral_eq_zero_iff' hm] at h
    have : ∫ r, d.inWeight r ∂d.area ≤ 0 :=
      integral_nonpos_of_ae (h.mono fun r hr => ENNReal.ofReal_eq_zero.1 hr)
    exact absurd hp.normalizer.2 (not_lt.2 this)
  have h1 : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hp.normalizer.1.lintegral_lt_top.ne
  exact (isProbabilityMeasure_normalize h0 h1).measure_univ

/-- The terminal law of a terminal history step: mass one and a measurable density. -/
theorem terminal_step_facts {R n : ℕ} [NeZero R] [LinearOrder (Bond R)] (hn : 3 ≤ n)
    (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ cut) :
    IsProbabilityMeasure (terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
      (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅) ∧
    ∀ (B : Finset (Bond R)) [DecidablePred (fun q : Config (Site R R) n =>
        q ∈ chart t.τ ∧ Ecut t.rate q < t.T)],
      Measurable (fun q : Config (Site R R) n =>
        ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
          Real.exp (-d.b * (U q + t.V q)) * d.Z ∅ (spinState q) *
            (∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) / compactZ t d.b U
          else 0)) := by
  have hn0 : 0 < n := by omega
  have hk := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg d hp hs U a₂ cut
    hstep
  have hj := HistoryJointLaw.proof n hn C P c₀ cPath hC hc₀ hcp R hR (Site R R) Empty (Bond R)
    d hp hs
  have hw := weighted_of_normalisation HistoryNormalisation.proof hn hC hc₀ hcp hR hp hs
  refine ⟨⟨?_⟩, fun B _ => ?_⟩
  · have hin := input_univ hp
    have hundo := hj.2.2.1
    have hmeas : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
        Collection.undo z.2 z.1) := by
      have heq : (fun z : State (Site R R) Empty n × d.Collection => Collection.undo z.2 z.1) =
          fun z => spinEquiv (Function.uncurry (d.weights ∅).undo z) :=
        funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
      rw [heq]
      exact spinEquiv.measurable.comp hw.undo
    have hjoint : d.jointLaw Set.univ = 1 := by
      rw [← hin, ← hundo, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    have hm : Measurable (fun z : State (Site R R) Empty n × d.Collection => z.1.1) :=
      measurable_fst.comp measurable_fst
    rw [← hk.2.2.1, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hjoint]
  · have := hw.finite
    have hZ : Measurable (d.Z ∅) :=
      hw.measurable.stronglyMeasurable.integral_prod_right'.measurable
    have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
      spinEquiv.measurable
    have hset : MeasurableSet {q : Config (Site R R) n | q ∈ chart t.τ ∧ Ecut t.rate q < t.T} :=
      ((isOpen_chart t.τ).inter (isOpen_ecut_lt t.rate t.T)).measurableSet
    have hpass : Measurable (fun q : Config (Site R R) n =>
        ∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) := by
      refine (continuous_finsetProd _ fun e _ => ?_).measurable
      unfold terminalPass
      exact cut.smooth.continuous.comp
        ((continuous_const.mul (continuous_chord e)).div_const _)
    have key : (fun q : Config (Site R R) n =>
        ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
          Real.exp (-d.b * (U q + t.V q)) * d.Z ∅ (spinState q) *
            (∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) / compactZ t d.b U
          else 0)) = fun q =>
        ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
          Real.exp (-d.b * d.energy (spinState q)) * d.Z ∅ (spinState q) *
            (∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) / compactZ t d.b U
          else 0) := by
      funext q
      split_ifs with h
      · have hmem : spinState q ∈ d.chart := by
          rw [hstep.2.2.1]; exact h.1
        have henergy := hstep.2.2.2.2.2.1 _ hmem
        rw [henergy]
        rfl
      · rfl
    rw [key]
    refine (Measurable.ite hset ?_ measurable_const).ennreal_ofReal
    exact ((((measurable_const.mul (hp.energy.1.comp hspin)).exp).mul (hZ.comp hspin)).mul
      hpass).div_const _

variable {s : Schedule} {hs : s.Valid}

/-- The terminal law of a chain is a probability measure and its densities are measurable. -/
theorem terminal_facts {D : Chain s hs} {φ : ℝ → ℝ} {t : Tests} {a₂ : ℝ}
    {cut : PassProfile 1 2} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hist : D.HistoryEquations φ t a₂ cut C P c₀ cPath) (hn : 3 ≤ s.n)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath)
    (hR : 3 ≤ s.sideAt false (Fin.last s.J))
    (hg : letI := s.levelNeZero hs false (Fin.last s.J)
      CutoffGuards (R := s.sideAt false (Fin.last s.J)) (n := s.n) t) :
    IsProbabilityMeasure (finalLaw D t a₂ cut ∅) ∧
      ∀ B, Measurable (finalDensity D t a₂ cut B) := by
  let := s.levelNeZero hs false (Fin.last s.J)
  let : NeZero (s.sideAt false s.J) := s.levelNeZero hs false (Fin.last s.J)
  let : LinearOrder (Bond (s.sideAt false (Fin.last s.J))) := (D.terminal false).order
  obtain ⟨hp, hsm, hstep, hb, hZ⟩ := (hist false).2.2.2
  have h := terminal_step_facts hn hR hg hC hc₀ hcp hp hsm hstep
  constructor
  · have h1 := h.1
    rw [hb, ← hZ] at h1
    exact h1
  · intro B
    classical
    have h2 := h.2 B
    rw [hb] at h2
    have e : finalDensity D t a₂ cut B = fun q =>
        ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
          Real.exp (-D.b s.J * ((D.laws false).U (Fin.last s.J) q + t.V q)) *
            (D.terminal false).data.Z ∅ (spinState q) *
            (∏ e ∈ Finset.univ \ B, terminalPass t.mesh 8 a₂ cut q e) /
            compactZ t (D.b s.J) ((D.laws false).U (Fin.last s.J)) else 0) := by
      funext q
      unfold finalDensity
      rw [hZ]
    rw [e]
    exact h2

end SigmaModel.GapTerminalPathLaw
