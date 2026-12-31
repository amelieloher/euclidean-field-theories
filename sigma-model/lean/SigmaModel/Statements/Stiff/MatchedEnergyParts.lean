module

public import SigmaModel.Statements.Stiff.MatchedParts

/-!
# u.clk.history-input: the parts of the matched energies, P2:L1976–1980, L2452–2463

`ObservationMatchedEnergy` and `TerminalMatchedEnergy` are reduced to one statement about the
restriction of a match to a smaller changed set, one about sums over bonds, and two about the lift
of a match of blocks to the fine sites. The compiled assembly is in
`Proofs/Stiff/MatchedEnergy/Assembly.lean`.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- P2:L1769, L1976–1980. A match about a set A gives a match about any set B whose neighbourhood
of radius s lies in the patch. The margins of B follow: the patch keeps away from the cuts in each
transformed axis, so s steps from B do not cross a cut. Distances from B are transported since
paths of neighbours are. Compare `HistoryPatchMatch`, where B lies in the inner half. -/
def MatchRestriction.Stmt : Prop :=
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'] (A : Finset (Site R R)) (A' : Finset (Site R' R'))
    (l : ℕ) (m : Match A A' l) (B : Finset (Site R R)) (B' : Finset (Site R' R')) (s : ℕ),
    neighbourhood B s ⊆ neighbourhood A l → neighbourhood B' s ⊆ neighbourhood A' l →
    (∀ x : neighbourhood A l, x.val ∈ B ↔ (m.equiv x).val ∈ B') →
    ∃ m' : Match B B' s, m'.sameGrid = m.sameGrid ∧ m'.sign = m.sign ∧ m'.shift = m.shift ∧
      ∀ (x : neighbourhood B s) (h : x.val ∈ neighbourhood A l),
        (m'.equiv x).val = (m.equiv ⟨x.val, h⟩).val

/-- P2:L1976–1980. A sum of a function of the bond chords changes by the same amount on two matched
patches. A changed bond has both ends in the neighbourhood of radius one of the changed set, and
the match transports neighbours; reflections reverse the orientation of a bond, which the chord
does not see. Source: `sum_adjacent` in `Proofs/Moves/InitialSelectors/Flow.lean`. -/
def BondIncrement.Stmt : Prop :=
  ∀ (n R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 3 ≤ R' →
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (s : ℕ) (m : Match A A' s), 1 ≤ s →
  ∀ (f : ℝ → ℝ) (q₀ q₁ : Config (Site R R) n) (v₀ v₁ : Config (Site R' R') n),
    (∀ x ∉ A, q₀ x = q₁ x) → (∀ x ∉ A', v₀ x = v₁ x) → m.agree q₀ v₀ → m.agree q₁ v₁ →
    (∑ e, f (chord q₁ e)) - ∑ e, f (chord q₀ e) = (∑ e, f (chord v₁ e)) - ∑ e, f (chord v₀ e)

/-- P2:L973–978, L2452–2457. The fine sites of a connected set of changed blocks have a match with
margin L(s-2)/2, given by the lift. This is `GluedFineMatch` with the larger margin which
`ObservationMatchedEnergy` needs. A fine site at that distance has its block within s/2+1.
Connectedness is needed: a translation by v blocks moves the fine sites by (L+1)v where the blocks
are long and by Lv elsewhere, and equal widths keep a connected set in one of the two regions. -/
def BlockFineMatch.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal → g.L = g'.L →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), 4 ≤ s →
    (m.sameGrid = true → g.fine = g'.fine) →
    (m.sameGrid = false → g.fine ≤ g'.fine ∧ g'.remainder = 0) →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ B₀ : Finset g.Y, B₀ ⊆ A → B₀.Nonempty → BlockConnected B₀ →
    let F := Finset.univ.filter fun x : g.X => g.index x ∈ B₀
    ∃ (F' : Finset g'.X) (m' : Match F F' (g.L*(s-2)/2)), m'.sameGrid = m.sameGrid ∧
      ∀ x : neighbourhood F (g.L*(s-2)/2), ∃ hx : g.index x.val ∈ neighbourhood A s,
        (m'.equiv x).val = (P.fine ⟨x.val, hx⟩).val

/-- P2:L2452–2457. A change of the fine spins over the changed blocks, at lifted sites the same on
both grids, changes two matched energies by almost the same amount. The components of the changed
set are changed one after the other; blocks of different components are not neighbours, so the
fields in between stay in the chart. This is the argument of `ClusterIncrement` with the larger
margin. Source: `BlockFineMatch`. -/
def BlockIncrement.Stmt : Prop :=
  ∀ (n : ℕ) (g g' : Grid), g.Legal → g'.Legal → g.L = g'.L →
  ∀ (τ C η : ℝ) (s₀ : ℕ) (same : Bool) (U : Config g.X n → ℝ) (U' : Config g'.X n → ℝ),
    0 < τ → 0 ≤ C → 0 < η → IncrementMatch same τ C η s₀ U U' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), m.sameGrid = same →
    4 ≤ s → s₀ ≤ g.L*(s-2)/2 →
    (same = true → g.fine = g'.fine) →
    (same = false → g.fine ≤ g'.fine ∧ g'.remainder = 0) →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (q₀ q₁ : Config g.X n) (v₀ v₁ : Config g'.X n),
    q₀ ∈ chart τ → q₁ ∈ chart τ → v₀ ∈ chart τ → v₁ ∈ chart τ →
    (∀ x, g.index x ∉ A → q₀ x = q₁ x) → (∀ x, g'.index x ∉ A' → v₀ x = v₁ x) →
    (∀ x, q₀ x.val = v₀ (P.fine x).val) → (∀ x, q₁ x.val = v₁ (P.fine x).val) →
    |(U q₁ - U q₀) - (U' v₁ - U' v₀)| ≤
      C * (Finset.univ.filter fun x : g.X => g.index x ∈ A).card *
        Real.exp (-η * ((g.L*(s-2)/2 : ℕ) : ℝ))

end
end SigmaModel
