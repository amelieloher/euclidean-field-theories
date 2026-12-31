module

public import SigmaModel.Defs.Hist.Omissions
public import SigmaModel.Defs.Moves.Families

/-!
# p.cpt.history/kernel, x.hist.omit (P2:L1809–1815, L1866–1878, L1885–1890)

Specialize the same history carrier to the Compact initial, observation and
terminal steps. The tagged rules are the prescribed tests on the running
domain. The additional chart guards come from the Compact test margins.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {R n : ℕ} [NeZero R]

def noObservation : Config Empty n := Empty.elim

def spinState (q : Config (Site R R) n) : State (Site R R) Empty n :=
  (q, noObservation)

def CutoffGuards (t : Tests) : Prop :=
  t.Valid ∧ 8 * t.T < t.τ ^ Compact.p ∧
    ∀ (q : Config (Site R R) n) x,
      0 ≤ weightedEnergy t.rate q x - t.Ezero q x ∧
        weightedEnergy t.rate q x - t.Ezero q x < t.T / 100

def InitialStep [LinearOrder (InitialLabel R)]
    (d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (t : Tests) : Prop :=
  d.block = id ∧ d.hasPaths = true ∧ d.chart = Set.univ ∧ d.running = Set.univ ∧
  d.output = {r | Ecut t.rate r.1 < 8 * t.T} ∧
  (∀ r, d.energy r = torusEnergy d.b r.1 / d.b) ∧
  (∀ z r, d.cutoff z r = 1) ∧
  ∀ j r, (d.rules j).pass r = t.initialPass d.b r.1 j

def TerminalStep [LinearOrder (Bond R)]
    (d : StepData (Site R R) Empty (Site R R) (Bond R) n) (t : Tests)
    (U : Config (Site R R) n → ℝ) (a₂ : ℝ) (cut : PassProfile 1 2) : Prop :=
  d.block = id ∧ d.hasPaths = decide (4 ≤ n) ∧
  d.chart = {r | r.1 ∈ chart t.τ} ∧
  d.running = {r | r.1 ∈ endpointRunning t} ∧
  d.output = {r | Ecut t.rate r.1 < t.T} ∧
  (∀ r ∈ d.chart, d.energy r = spinEnergy t U r.1) ∧
  (∀ x, ∀ r ∈ d.chart, d.cutoff (Sum.inl x) r = t.χ r.1 x) ∧
  ∀ j, ∀ r ∈ d.running, (d.rules j).pass r = terminalPass t.mesh 8 a₂ cut r.1 j

variable (g : Grid) [LinearOrder g.TestLabel]

def ObservationStep (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (θ : ℝ) (a : Allocation g) : Prop :=
  d.block = g.index ∧ d.obsBlock = id ∧ d.hasPaths = decide (4 ≤ n) ∧
  d.chart = {r | r.1 ∈ chart t.τ} ∧ d.running = g.running φ t ∧
  d.output = {r | Ecut t.rate r.2 < 8 * t.T ∧
    ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ} ∧
  (∀ r ∈ d.chart, d.energy r = g.Aincoming φ t U r) ∧
  (∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) ∧
  (∀ x, ∀ r ∈ d.chart, d.cutoff (Sum.inl x) r = t.χ r.1 x) ∧
  (∀ y, ∀ r ∈ d.chart, d.cutoff (Sum.inr y) r =
    t.noiseCut.f (g.noiseChord φ r.1 r.2 y)) ∧
  (∀ r ∈ d.output, r ∈ d.running) ∧
  (∀ V ∈ chart t.τ, ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
    q ∈ chart (t.τ / 4) ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) ∧
  ∀ j, ∀ r ∈ d.running, (d.rules j).pass r = a.pass φ t d.b θ r.1 r.2 (S r.2) j

def observationCutoffLabels (D : Finset g.Y) : Finset g.TestLabel :=
  D.image fun y => Sum.inr (Sum.inr (Sum.inl y))

def initialCutoffLabels (D : Finset (Site R R)) : Finset (InitialLabel R) :=
  D.image Sum.inr

def badOutput (t : Tests) (D : Finset (Site R R)) : Set (Config (Site R R) n) :=
  {q | ∀ x ∈ D, t.χ q x < 1}


def reservedBonds (t : Tests) (D : Finset (Site R R)) : Finset (Bond R) :=
  Finset.univ.filter fun e => ∃ x ∈ D, bondDistance x e ≤ t.rcut

def initialReservedLabels (t : Tests) (D : Finset (Site R R)) :
    Finset (InitialLabel R) :=
  (reservedBonds t D).image Sum.inl

def observationReservedLabels (t : Tests) (D : Finset g.Y) : Finset g.TestLabel :=
  (reservedBonds t D).image fun e => Sum.inr (Sum.inl (Sum.inl e))

end
end SigmaModel.Hist

