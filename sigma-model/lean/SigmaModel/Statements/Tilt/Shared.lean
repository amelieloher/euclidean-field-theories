module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Statements.Geom.ShortRotation

/-!
# u.tilt.component, u.tilt.marginmoment (P2:L5668–5693): the pieces of the replay
`TiltReplay` follows from the coupling of the observations, `TiltNoiseCoupling`, and the coupling
of the words, `TiltWordCoupling`. The latter follows from the sampler of one attempt, the law of
the shared run, its restriction to a component, the comparison of the restricted runs and the
probability of a split.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- The coupling of the observations of one step by the rotation which takes one normalised
block mean to the other (P2:L5594–5603, L5668–5671). At opposite means take minus the
identity. The law of each observation is invariant under rotations about its mean. -/
def TiltNoiseCoupling.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∀ g : Grid, g.Legal → ∀ b : ℝ, 0 < b →
  ∃ N : Kernel (Config g.X n × Config g.X n) (Config g.Y n × Config g.Y n),
    IsMarkovKernel N ∧ ∀ v v' : Config g.X n,
      (∀ y, 1/2 ≤ ‖g.mean φ v y‖ ∧ 1/2 ≤ ‖g.mean φ v' y‖) →
      Bg.IsCoupling (g.noiseLaw φ t b v) (g.noiseLaw φ t b v') (N (v,v')) ∧
      ∀ᵐ z ∂N (v,v'), ∀ y, ∃ (u u' : Sph n) (O : Amb n →L[ℝ] Amb n),
        (u : Amb n) = hat (g.mean φ v y) ∧ (u' : Amb n) = hat (g.mean φ v' y) ∧
        (∀ w, ‖O w‖ = ‖w‖) ∧ O u = (u' : Amb n) ∧
        ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u u' ∧
        (-1 < inner ℝ (u : Amb n) (u' : Amb n) → O = Bg.shortestRotation u u') ∧
        O (z.1 y) = (z.2 y : Amb n)

/-- The coupling of the words of two runs from any two states, with margins (P2:L5673–5693).
All constants precede the grid and the strength. -/
def TiltWordCoupling.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∃ (C' : ℝ) (P' : ℕ) (Cs : ℝ → ℝ), 1 ≤ C' ∧ (∀ a, 0 < a → a < 1 → 0 < Cs a) ∧
  ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n, Hist.RuleProperties d C P c₀ cPath →
    Hist.RuleSmooth d C P → d.block = g.index → d.obsBlock = id →
  ∃ κ, IsWordCoupling d C' P' Cs κ

/-- The outcome of one attempt by rejection with shared proposals and shared uniforms
(P2:L5671–5675). A proposal is a success or a reference mark with equal probabilities, and its
density is at most 2C. Before the first acceptance in either run, a proposal is accepted in
exactly one of them with probability at most 1/C times the distance of the densities, and in at
least one with probability at least 1/(2C). -/
def TiltOutcomeSampler.Stmt : Prop :=
  ∀ (X Y B : Type) [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B] (n : ℕ)
    (block : X → B) (obsBlock : Y → B) (j : MoveRule X Y B block obsBlock n) (C : ℝ),
    1 ≤ C → j.Normalized → (∀ r mark, j.fail (r,mark) ≤ C) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (out : Hist.State X Y n × Ω → Unit ⊕ j.Mark)
      (differ : Set ((Hist.State X Y n × Hist.State X Y n) × Ω)), IsSampler j ν out differ 2

/-- A seed which is read for the first time is independent of all that was read before
(P2:L5679–5684). `next` names the seed which is read, and neither it nor `G` depends on the value
of this seed. -/
def TiltFreshSeed.Stmt : Prop :=
  ∀ (J : Type) [Fintype J] [LinearOrder J] (Ω : J → Type) [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)] (N : ℕ),
  let set := fun (z : Seeds J Ω N) (i : J × Fin (N+1)) (x : Ω i.1) =>
    ((z.1, Function.update z.2 i.1 (Function.update (z.2 i.1) i.2 x)) : Seeds J Ω N)
  ∀ next : Seeds J Ω N → Option (J × Fin (N+1)),
    (∀ i, MeasurableSet {z | next z = some i}) →
    (∀ z i x, next z = some i → next (set z i x) = some i) →
  ∀ G : ∀ i : J × Fin (N+1), Seeds J Ω N × Ω i.1 → ℝ≥0∞, (∀ i, Measurable (G i)) →
    (∀ z i x w, next z = some i → G i (set z i x, w) = G i (z,w)) →
    (∫⁻ z, (match next z with
      | none => 0
      | some i => G i (z, z.2 i.1 i.2)) ∂seedLaw ν N) =
    ∫⁻ z, (match next z with
      | none => 0
      | some i => ∫⁻ w, G i (z,w) ∂ν i.1) ∂seedLaw ν N

/-- The shared run is a word with the law of the full run (P2:L5675, L1781–1833). -/
def TiltSharedLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ d : Hist.StepData X Y (Site R R) J n, Hist.RuleProperties d C P c₀ cPath →
    Hist.RuleSmooth d C P →
  ∀ (Ω : J → Type) [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    (out : ∀ j, Hist.State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
    (differ : ∀ j, Set ((Hist.State X Y n × Hist.State X Y n) × Ω j)) (K : ℝ),
    (∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K) →
  ∃ W : Hist.State X Y n × Seeds J Ω d.budget → d.Word, Measurable W ∧
    ∀ r ∈ d.inputSupport,
      (∀ᵐ ω ∂seedLaw ν d.budget, (W (r,ω)).Valid ∧ (W (r,ω)).1.1 = Finset.univ ∧
        (W (r,ω)).attempts = sharedRun d out Finset.univ ω r d.budget) ∧
      (seedLaw ν d.budget).map (fun ω => W (r,ω)) = wordDraw d r

/-- Lipschitz bounds of the weights and of finite products of moves, in chord distance
(P2:L5669–5672, L5688–5690). A move acts on each block separately, and a supported word which
starts in the input support moves a block at most C times. -/
def TiltRuleLipschitz.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∃ C' : ℝ, 1 ≤ C' ∧
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ d : Hist.StepData X Y (Site R R) J n, Hist.RuleProperties d C P c₀ cPath →
    Hist.RuleSmooth d C P →
  let δ := fun (D : Finset (Site R R)) (r r' : Hist.State X Y n) =>
    ∑ z ∈ Finset.univ.filter (fun z : X ⊕ Y => d.blockOf z ∈ D),
      dist (joinState r z) (joinState r' z)
  (∀ j r r', |(d.rules j).pass r - (d.rules j).pass r'| ≤
      C' * d.b^P * δ (d.rules j).patch r r' ∧
    ∀ mark, |(d.rules j).fail (r,mark) - (d.rules j).fail (r',mark)| ≤
      C' * d.b^P * δ (d.rules j).patch r r') ∧
  ∀ r ∈ d.inputSupport, ∀ l : List (Attempt d.rules), SupportedWord r l →
    ∀ (r' : Hist.State X Y n) (o : Site R R),
      δ {o} (runState r l) (runState r' l) ≤ C' * δ {o} r r'

/-- Restriction of a run to a component (P2:L5679–5682). If all labels which fail near the
closed neighbourhood of `A` belong to `A`, then the attempts of the full run in this
neighbourhood are the run on it alone, and both runs have the same spins on its patches. -/
def TiltSharedRestrict.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ d : Hist.StepData X Y (Site R R) J n, Hist.RuleProperties d C P c₀ cPath →
  ∀ (Ω : J → Type) (out : ∀ j, Hist.State X Y n × Ω j → Unit ⊕ (d.rules j).Mark),
    (∀ j r r' w, (d.rules j).pass r = (d.rules j).pass r' →
      (∀ mark, (d.rules j).fail (r,mark) = (d.rules j).fail (r',mark)) →
      out j (r,w) = out j (r',w)) →
    (∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark)) →
  ∀ (ω : Seeds J Ω d.budget), ∀ r ∈ d.inputSupport, ∀ A : Finset J,
    let S := Hist.neighbourhood d.rules A
    let l := sharedRun d out Finset.univ ω r d.budget
    let l₀ := sharedRun d out S ω r d.budget
    (∀ a ∈ failuresOf d l, (Hist.neighbours d.rules a ∩ S).Nonempty → a ∈ A) →
    (l.filter fun a => a.1 ∈ S) = l₀ ∧ failuresOf d l₀ ⊆ A ∧
      ∀ j ∈ S, ∀ z : X ⊕ Y, d.blockOf z ∈ (d.rules j).patch →
        joinState (runState r l) z = joinState (runState r l₀) z

/-- Comparison of the two runs near a connected set which contains all failures there: they
split, or they make the same attempts and the discrepancy grows by a bounded factor
(P2:L5683–5692). -/
def TiltSharedCompare.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∃ C' : ℝ, 1 ≤ C' ∧
  ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n, Hist.RuleProperties d C P c₀ cPath →
    Hist.RuleSmooth d C P → d.block = g.index → d.obsBlock = id →
  ∀ (Ω : g.TestLabel → Type)
    (out : ∀ j, Hist.State g.X g.Y n × Ω j → Unit ⊕ (d.rules j).Mark)
    (differ : ∀ j, Set ((Hist.State g.X g.Y n × Hist.State g.X g.Y n) × Ω j)),
    (∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark)) →
    (∀ j r r' w, ((r,r'),w) ∉ differ j → out j (r,w) = out j (r',w)) →
  ∀ (ω : Seeds g.TestLabel Ω d.budget), ∀ r ∈ d.inputSupport, ∀ r' ∈ d.inputSupport,
  ∀ A : Finset g.TestLabel, A.Nonempty →
    let S := Hist.neighbourhood d.rules A
    let l := fun q => sharedRun d out S ω q d.budget
    failuresOf d (l r) ⊆ A → failuresOf d (l r') ⊆ A →
    ((r,r'),ω) ∈ splitEvent d out differ A ∨
      ∀ y ∈ componentPatch d A,
        edist ((runState r (l r)).2 y) ((runState r' (l r')).2 y) ≤
          ENNReal.ofReal C' * discrepancy d A r r'

/-- The probability that the two runs split near `A` (P2:L5679–5693). As long as only labels of
`A` failed there are at most C'(1+log b)^P'|A| attempts, each reads a fresh seed, and before the
first difference the two outcomes differ with probability at most linear in the initial
discrepancy. -/
def TiltSharedSplit.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath K : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath → 0 < K →
  ∃ (C' : ℝ) (P' : ℕ), 1 ≤ C' ∧
  ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n, Hist.RuleProperties d C P c₀ cPath →
    Hist.RuleSmooth d C P → d.block = g.index → d.obsBlock = id →
  ∀ (Ω : g.TestLabel → Type) [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    (out : ∀ j, Hist.State g.X g.Y n × Ω j → Unit ⊕ (d.rules j).Mark)
    (differ : ∀ j, Set ((Hist.State g.X g.Y n × Hist.State g.X g.Y n) × Ω j)),
    (∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K) →
  ∀ A : Finset g.TestLabel, Hist.connected d.rules A →
    MeasurableSet (splitEvent d out differ A) ∧
    ∀ r ∈ d.inputSupport, ∀ r' ∈ d.inputSupport,
      seedLaw ν d.budget {ω | ((r,r'),ω) ∈ splitEvent d out differ A} ≤
        ENNReal.ofReal (C' * (1+Real.log d.b)^P' * A.card) *
          min 1 (ENNReal.ofReal (C' * d.b^P') * discrepancy d A r r')

end SigmaModel
