module

public import SigmaModel.Defs.Ends.Selection
public import SigmaModel.Statements.Bg.Lattice.TorusPaths

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace
P2:L1657–1661, L1671–1684, L1740.
The old/new balance and the new-power maximum are local tests for the
full weighted energy. These tests are specific to the endpoint replacements.
The running domain and the counts at n=3 are those of Moves (`CompactRunningSpin`,
`CompactSupportedCounts`, `CompactTerminalCounts`).
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

/-- P2:L1671–1675. Uniform summation over the legal tori, including wrapped balls. -/
def CompactBondWeightSum.Stmt : Prop :=
  ∃ Cw : ℝ, 0 < Cw ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ rate : ℝ, 0 < rate → rate < 1 →
      ∀ x : Site R R,
        (∑ e : Bond R, Real.exp (-rate * bondDistance x e)) ≤ Cw * rate⁻¹ ^ 2

/-- P2:L1661, L1673, L1683. The local quantities tested in L1740 imply
the corresponding full weighted changes at every site. The old/new comparison
remains sufficient at rate times radius as large as six. -/
def CompactReplacementPowerTests.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ d : Tests, d.Valid →
    ∀ (Cw : ℝ), 0 < Cw →
    (∀ x : Site R R,
      (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) ≤ Cw * d.rate⁻¹ ^ 2) →
    ∀ (q q' : Config (Site R R) 3) (P : Finset (Site R R)),
      (∀ z ∉ P, q' z = q z) →
    (∀ a : ℝ, 0 ≤ a → OrdinaryReplacementTest d Cw a q q' P →
      ∀ x, weightedEnergy d.rate q' x - weightedEnergy d.rate q x ≤ a) ∧
    ∀ (y : Site R R) (k : ℕ), d.rate * k ≤ 6 →
      (∀ e ∈ touchingBonds P, siteDist y e.1 ≤ k ∧ siteDist y e.tip ≤ k) →
      ∀ x, Real.exp (d.rate * siteDist x y) *
        (weightedEnergy d.rate q' x - weightedEnergy d.rate q x) ≤ replacementBalance q q' P

end SigmaModel
