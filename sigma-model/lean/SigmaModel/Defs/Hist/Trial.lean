module

public import SigmaModel.Defs.Hist.Observation

/-!
# p.cpt.history/smooth (P2:L1815, L1878, L3011)

A trial ratio changes the attempt factors on a fixed mark space. The energy,
cutoffs, maps and all reference laws are the same.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Hist

noncomputable section

open Compact

variable {X Y J : Type} {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

abbrev TrialFactors := (j : J) → (d.rules j).RatioFamily

def StepData.trial (f : TrialFactors d) (θ : ℝ) : StepData X Y (Site R R) J n where
  block := d.block
  obsBlock := d.obsBlock
  rules j := (f j).ruleAt θ
  b := d.b
  energy := d.energy
  chart := d.chart
  running := d.running
  output := d.output
  cutoff := d.cutoff
  cutoffPatch := d.cutoffPatch
  pathEquiv := d.pathEquiv
  hasPaths := d.hasPaths
  budget := d.budget
  cap := d.cap

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def trialRange : Set ℝ := Set.Icc (1 / 2) 2

/-- The spin derivatives of attempt factors are continuous in the trial
ratio; the fixed-order envelopes are uniform over its compact interval. -/
def TrialContinuous (f : TrialFactors d) : Prop :=
  (∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
    ∀ j, ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
    ∀ θ ∈ trialRange, ∀ mark r,
      (r, mark) ∈ ((d.trial f θ).rules j).support → (d.rules j).map mark r ∈ K → r ∈ K') ∧
  ∀ j, (f j).ContinuousJets

end
end SigmaModel.Hist

