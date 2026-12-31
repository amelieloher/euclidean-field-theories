module

public import SigmaModel.Defs.Hist.Deletion
public import SigmaModel.Defs.Moves.Match

/-!
# x.hist.incoming, x.hist.localtest (P2:L1968–1980, L2139–2153, L2176–2192)

The existing RulePatchMap identifies the fine offsets, observation sites
and candidate marks. Retained histories have a common cap and tie-free
priorities. The reference-measure comparison is a theorem.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {X Y J X' Y' J' : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
  {m : Compact.Match A A' l}
  (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)

def patchCutoffs (z : X ⊕ Y) (z' : X' ⊕ Y') : Prop :=
  (d.cutoffPatch z ⊆ Compact.neighbourhood A l ∨
    d'.cutoffPatch z' ⊆ Compact.neighbourhood A' l) →
    d.cutoffPatch z ⊆ Compact.neighbourhood A l ∧
    d'.cutoffPatch z' ⊆ Compact.neighbourhood A' l ∧
    (∀ x : Compact.neighbourhood A l,
      x.val ∈ d.cutoffPatch z ↔ (m.equiv x).val ∈ d'.cutoffPatch z') ∧
    ∀ r r', P.agree r r' → d.cutoff z r = d'.cutoff z' r'

/-- The local correspondence from P2:L1769, including cutoff stencils.
Only labels whose full patches fit in the inner neighbourhood are needed. -/
structure MatchedRules where
  labels : {j : J // (d.rules j).patch ⊆ Compact.neighbourhood A (l / 2)} ≃
    {j : J' // (d'.rules j).patch ⊆ Compact.neighbourhood A' (l / 2)}
  rules : ∀ j, P.rulesAgree (d.rules j.val) (d'.rules (labels j).val) d.hasPaths
  fineCutoffs : ∀ x, patchCutoffs d d' P (Sum.inl x.val) (Sum.inl (P.fine x).val)
  noiseCutoffs : ∀ y, patchCutoffs d d' P (Sum.inr y.val) (Sum.inr (P.observation y).val)

def MatchedEnergy (C : ℝ) (Q : ℕ) (α : ℝ) (sStar : ℕ) : Prop :=
  ∀ (B : Finset (Site R R)) (B' : Finset (Site R' R')) (s : ℕ), sStar ≤ s →
    Compact.neighbourhood B s ⊆ Compact.neighbourhood A l →
    Compact.neighbourhood B' s ⊆ Compact.neighbourhood A' l →
    (∀ x : Compact.neighbourhood A l, x.val ∈ B ↔ (m.equiv x).val ∈ B') →
    ∀ r₀ ∈ d.chart, ∀ r₁ ∈ d.chart, ∀ r₀' ∈ d'.chart, ∀ r₁' ∈ d'.chart,
    d.Agree (Finset.univ \ B) r₀ r₁ → d'.Agree (Finset.univ \ B') r₀' r₁' →
    P.agree r₀ r₀' → P.agree r₁ r₁' →
    |(d.energy r₁ - d.energy r₀) - (d'.energy r₁' - d'.energy r₀')| ≤
      C * d.b ^ Q * B.card * Real.exp (-α * s)

def StepData.tieFree (g : d.Word) : Prop :=
  ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k

def retainedWords (B : Finset (Site R R)) (cap : ℕ) : Set d.Word :=
  {g | g.IsHistory cap ∧ g.sites ⊆ B ∧ d.tieFree g}

def retainedCollections (B : Finset (Site R R)) (cap : ℕ) : Set d.Collection :=
  {γ | Collection.Valid cap γ ∧ ∀ g ∈ memberList γ, g ∈ retainedWords d B cap}

def retainedReference (B : Finset (Site R R)) (cap : ℕ) :
    Measure (retainedCollections d B cap) :=
  Measure.comap Subtype.val (d.weights ∅).reference

/-- Common retained marked space. Its reference and the actual local factors
are transported, including the empty atom. -/
structure RetainedMatch (B : Finset (Site R R)) (B' : Finset (Site R' R')) where
  words : retainedWords d B (min d.cap d'.cap) ≃ᵐ
    retainedWords d' B' (min d.cap d'.cap)
  wordReference : MeasurePreserving words
    (Measure.comap Subtype.val (historyReference (rules := d.rules)
      (budget := d.budget) d.cap))
    (Measure.comap Subtype.val (historyReference (rules := d'.rules)
      (budget := d'.budget) d'.cap))
  collections : retainedCollections d B (min d.cap d'.cap) ≃ᵐ
    retainedCollections d' B' (min d.cap d'.cap)
  reference : MeasurePreserving collections
    (retainedReference d B (min d.cap d'.cap)) (retainedReference d' B' (min d.cap d'.cap))
  members : ∀ γ g, g.val ∈ memberList γ.val ↔ (words g).val ∈ memberList (collections γ).val
  sites : ∀ g x, x.val ∈ g.val.sites ↔ (m.equiv x).val ∈ (words g).val.sites
  count : ∀ g, g.val.1.count = (words g).val.1.count
  weight : ∀ (g : retainedWords d B (min d.cap d'.cap)) r r', P.agree r r' →
    d.localWeight g.val r = d'.localWeight (words g).val r'
  undo : ∀ γ r r', P.agree r r' →
    P.agree (Collection.undo γ.val r) (Collection.undo (collections γ).val r')

def RetainedMatch.exclusions {B B'} (e : RetainedMatch d d' P B B')
    (E : Set d.Word) (E' : Set d'.Word) : Prop :=
  ∀ g, g.val ∈ E ↔ (e.words g).val ∈ E'

end
end SigmaModel.Hist


