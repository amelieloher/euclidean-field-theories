module

public import SigmaModel.Defs.Hist.Weights

/-!
# Move family input for p.cpt.history, l.hist.prefix, l.hist.inverse
(P2:L1482–1536, L1708–1769, L1847–1857, L1968–1980).

All quantitative constants precede the step and its period. The all-order
bounds are fixed-volume bounds for differentiation under the integral.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

def logarithmic (C : ℝ) (P : ℕ) (b : ℝ) : ℝ :=
  C * (1 + Real.log b) ^ P

def StepData.blockOf (d : StepData X Y (Site R R) J n) :
    X ⊕ Y → Site R R := Sum.elim d.block d.obsBlock

def StepData.Agree (d : StepData X Y (Site R R) J n) (A : Finset (Site R R))
    (r r' : State X Y n) : Prop :=
  ∀ z, d.blockOf z ∈ A → joinState r z = joinState r' z

def setDiameter (A : Finset (Site R R)) : ℕ :=
  A.sup fun x => A.sup fun y => siteDist x y

/-- The distance is read for nonempty sets. -/
def setDistance (A D : Finset (Site R R)) : ℕ :=
  if h : (A ×ˢ D).Nonempty then (A ×ˢ D).inf' h (fun xy => siteDist xy.1 xy.2) else 0


def admissibleJet {m : ℕ} (I : Fin m → X ⊕ Y) : Prop :=
  1 ≤ m ∧ (m ≤ 8 ∨ m = 9 ∧ ∀ i, (I i).isRight)

variable (d : StepData X Y (Site R R) J n)

/-- P2:L1968–1980, on the same grid including wrapped balls, across chart components. -/
structure Incoming (C : ℝ) (P : ℕ) (α : ℝ) (sStar : ℕ) : Prop where
  bounds : ∀ r ∈ d.chart, ∀ m (I : Fin m → X ⊕ Y) v,
    admissibleJet I → (∀ i, ‖v i‖ ≤ 1) →
    |jointJet d.energy r I v| ≤ C * d.b ^ P *
      Real.exp (-α * diameter (d.blockOf ∘ I))
  jetAgreement : ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ m (I : Fin m → X ⊕ Y) v,
    admissibleJet I → (∀ i, ‖v i‖ ≤ 1) → ∀ i l,
      d.Agree (Finset.univ.image (d.blockOf ∘ I)) r r' →
      d.Agree (ball (d.blockOf (I i)) l) r r' →
      |jointJet d.energy r I v - jointJet d.energy r' I v| ≤
        C * d.b ^ P * Real.exp (-α * l)
  increment : ∀ (A : Finset (Site R R)) s, sStar ≤ s →
    ∀ r₀ ∈ d.chart, ∀ r₁ ∈ d.chart, ∀ r₀' ∈ d.chart, ∀ r₁' ∈ d.chart,
      d.Agree (Finset.univ \ A) r₀ r₁ → d.Agree (Finset.univ \ A) r₀' r₁' →
      d.Agree (Compact.neighbourhood A s) r₀ r₀' → d.Agree (Compact.neighbourhood A s) r₁ r₁' →
      |(d.energy r₁ - d.energy r₀) - (d.energy r₁' - d.energy r₀')| ≤
        C * d.b ^ P * A.card * Real.exp (-α * s)

/-- Quantitative and qualitative properties of the actual moves.
The change-of-variables fields express the inverse area Jacobians. -/
structure RuleProperties (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) : Prop where
  positive : 1 ≤ C ∧ 1 ≤ d.b ∧ 0 < c₀ ∧ 0 < cPath
  domains : IsOpen d.chart ∧ MeasurableSet d.running ∧ MeasurableSet d.output ∧
    d.inputSupport ⊆ d.running ∧ d.running ⊆ d.chart ∧ d.output ⊆ d.chart
  energy : Measurable d.energy ∧ SmoothOn d.energy d.chart
  normalizer : Integrable d.inWeight d.area ∧ 0 < ∫ r, d.inWeight r ∂d.area
  normalized : ∀ j, (d.rules j).Normalized
  locality : ∀ j, (d.rules j).Local
  markCompact : ∀ j, IsCompact (Set.univ : Set (d.rules j).Mark)
  failBound : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C
  patch : ∀ j, (d.rules j).patch ⊆ ball (d.rules j).centre
    (Nat.ceil (logarithmic C P d.b))
  overlap : ∀ x, (Finset.univ.filter fun j => x ∈ (d.rules j).moving).card ≤ C
  labelsAt : ∀ x, (Finset.univ.filter fun j => (d.rules j).centre = x).card ≤ C
  moving : ∀ j, (d.rules j).moving.Nonempty ∧ (d.rules j).moving.card ≤ C
  blockSize : ∀ x, (Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x).card ≤ C
  fineCutoff : ∀ x q V V', d.cutoff (Sum.inl x) (q, V) = d.cutoff (Sum.inl x) (q, V')
  cutoffCount : ∀ j, (Finset.univ.filter fun z =>
    (d.cutoffPatch z ∩ (d.rules j).moving).Nonempty).card ≤ C
  cutoffLocal : ∀ z r r', d.Agree (d.cutoffPatch z) r r' → d.cutoff z r = d.cutoff z r'
  cutoff : ∀ z, Measurable (d.cutoff z) ∧ SmoothOn (d.cutoff z) Set.univ ∧
    ∀ r, 0 ≤ d.cutoff z r ∧ d.cutoff z r ≤ 1
  cutoffCentre : ∀ z, d.blockOf z ∈ d.cutoffPatch z
  cutoffPatch : ∀ z j, (d.cutoffPatch z ∩ (d.rules j).moving).Nonempty →
    d.cutoffPatch z ⊆ (d.rules j).patch
  outputCutoffs : ∀ r ∈ d.output, ∀ z, d.cutoff z r = 1
  passOutput : ∀ r ∈ d.running, (∀ j, 0 < (d.rules j).pass r) → r ∈ d.output
  blockMap : ∀ j, (d.rules j).BlockMaps
  jacobian : ∀ j mark, Measurable (d.invJac j mark) ∧
    d.area.map ((d.rules j).map mark) =
      d.area.withDensity (fun r => ENNReal.ofReal (d.invJac j mark r)) ∧
    ∀ r, 0 < d.invJac j mark r ∧ d.invJac j mark r ≤ C
  jacLocal : ∀ j mark r r', d.Agree (d.rules j).patch r r' →
    d.invJac j mark r = d.invJac j mark r'
  descent : ∀ j mark r, (r, mark) ∈ (d.rules j).support →
    (r ∈ d.chart ∨ (d.rules j).map mark r ∈ d.chart) →
    r ∈ d.chart ∧ (d.rules j).map mark r ∈ d.chart ∧
      d.energy ((d.rules j).map mark r) - d.energy r ≤ -c₀
  compactPreimages : ∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
    ∀ j, ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
      ∀ mark r, (r, mark) ∈ (d.rules j).support → (d.rules j).map mark r ∈ K → r ∈ K'
  path : d.hasPaths = true → ∀ j mark r, (r, mark) ∈ (d.rules j).support → r ∈ d.chart →
    (d.rules j).path mark 0 r = r ∧ (d.rules j).path mark 1 r = (d.rules j).map mark r ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      d.pathEquiv j mark s r = (d.rules j).path mark s r ∧
      (d.rules j).path mark s r ∈ d.chart ∧
      d.energy ((d.rules j).path mark s r) - d.energy r ≤
        C / Real.sqrt d.b * s - cPath * s ^ 2
  pathLocal : d.hasPaths = true → ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r x,
    x ∉ (d.rules j).moving → d.Agree {x} ((d.rules j).path mark s r) r
  pathSpeed : d.hasPaths = true → ∀ j mark r s t,
    0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → ∀ z : X ⊕ Y,
      ‖(joinState ((d.rules j).path mark s r) z : Amb n) -
        (joinState ((d.rules j).path mark t r) z : Amb n)‖ ≤ C * |s - t|
  pathJacobian : d.hasPaths = true → ∀ j mark s, 0 ≤ s → s ≤ 1 →
    d.area.map (d.pathEquiv j mark s) =
      d.area.withDensity (fun r => ENNReal.ofReal (d.pathInvJac j mark s r)) ∧
    ∀ r, 0 < d.pathInvJac j mark s r ∧ d.pathInvJac j mark s r ≤ C
  noiseMonotone : ∀ j mark r, (r, mark) ∈ (d.rules j).support → r ∈ d.chart →
    (∀ y, d.cutoff (Sum.inr y) r ≤ d.cutoff (Sum.inr y) ((d.rules j).map mark r)) ∧
    (d.hasPaths = true → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ y,
      d.cutoff (Sum.inr y) r ≤ d.cutoff (Sum.inr y) ((d.rules j).path mark s r))
  runCount : ∀ r ∈ d.inputSupport, ∀ word : List (Attempt d.rules), SupportedWord r word →
    (∀ k ≤ word.length, runState r (word.take k) ∈ d.running) ∧
    ∀ x, (word.filter fun a => a.2.isSome && x ∈ (d.rules a.1).moving).length ≤ C
  pathRunning : d.hasPaths = true → ∀ r ∈ d.inputSupport,
    ∀ word : List (Attempt d.rules), SupportedWord r word →
    ∀ j mark, (runState r word, mark) ∈ (d.rules j).support →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (d.rules j).path mark s (runState r word) ∈ d.running
  cap : C * Fintype.card (Site R R) ≤ d.cap ∧
    (∑ j, (1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ))) ≤ d.budget ∧
    ∀ j, 2 * d.cap * (neighbours d.rules j).card ≤ d.budget


def vectorJet {m : ℕ} (f : State X Y n → Amb n) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) : Amb n :=
  jet (f ∘ splitState) (joinState r) I v

/-- Fixed-volume smoothness and dominated jets of each local ingredient.
P2:L1510–1512, L1714–1724, L1760. -/
structure RuleSmooth (C : ℝ) (P : ℕ) : Prop where
  factors : ∀ j mark, SmoothOn (d.rules j).pass Set.univ ∧
    SmoothOn (fun r => (d.rules j).fail (r, mark)) Set.univ ∧
    SmoothOn (d.invJac j mark) Set.univ
  jacMeasurable : ∀ j, Measurable (fun z : (d.rules j).Mark × State X Y n =>
    d.invJac j z.1 z.2)
  maps : ∀ j mark z, ∀ T : State X Y n → State X Y n,
    (T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm) →
    ContDiffOn ℝ ∞ (normalizedExtension (fun r => (joinState (T (splitState r)) z : Amb n)))
      (ambientChart Set.univ)
  quantitative : ∀ m (I : Fin m → X ⊕ Y) v r, 1 ≤ m → m ≤ 9 →
    (∀ i, ‖v i‖ ≤ 1) →
    (∀ z, |jointJet (d.cutoff z) r I v| ≤ C * d.b ^ P) ∧
    ∀ j mark, |jointJet (d.rules j).pass r I v| ≤ C * d.b ^ P ∧
      |jointJet (fun r => (d.rules j).fail (r, mark)) r I v| ≤ C * d.b ^ P ∧
      |jointJet (d.invJac j mark) r I v| ≤ C
  mapBound : ∀ m (I : Fin m → X ⊕ Y) v r, 1 ≤ m → m ≤ 10 →
    (∀ i, ‖v i‖ ≤ 1) → ∀ j mark z,
      ‖vectorJet (fun r => (joinState ((d.rules j).map mark r) z : Amb n)) r I v‖ ≤ C ∧
      ‖vectorJet (fun r => (joinState (((d.rules j).map mark).symm r) z : Amb n)) r I v‖ ≤ C
  allOrders : ∀ m, ∃ K : ℝ, 0 < K ∧ ∀ (I : Fin m → X ⊕ Y) v r,
    (∀ i, ‖v i‖ ≤ 1) →
    (∀ z, |jointJet (d.cutoff z) r I v| ≤ K) ∧
    ∀ j mark, |jointJet (d.rules j).pass r I v| ≤ K ∧
      |jointJet (fun r => (d.rules j).fail (r, mark)) r I v| ≤ K ∧
      |jointJet (d.invJac j mark) r I v| ≤ K ∧ ∀ z,
      ‖vectorJet (fun r => (joinState ((d.rules j).map mark r) z : Amb n)) r I v‖ ≤ K ∧
      ‖vectorJet (fun r => (joinState (((d.rules j).map mark).symm r) z : Amb n)) r I v‖ ≤ K

end
end SigmaModel.Hist






