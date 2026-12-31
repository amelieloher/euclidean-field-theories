module

public import SigmaModel.Defs.Moves.Families
public import SigmaModel.Statements.Moves.Count

/-!
# p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536)

Existence and uniform bounds for the initial and later stages. The later
n=3 replacement case is a separate construction. The pass-extension and
selector obligations are explicitly exposed for the observation stage.
-/

@[expose] public section

open SigmaModel.Compact
namespace SigmaModel

noncomputable section

/-- A local smooth extension of the prescribed pass with quantitative jets.
P2:L1166, L1759–1760. This is a property of the actual pass family, including
at its zeros. -/
def LocalPassExtension {X Y J : Type*} {R n : ℕ} [NeZero R]
    [Fintype X] [Fintype Y]
    (block : X → Site R R) (obsBlock : Y → Site R R)
    (P : PassData X Y (Site R R) J n) (b C : ℝ) (k : ℕ) : Prop :=
  ∀ j, (∀ r, 0 ≤ P.pass j r ∧ P.pass j r ≤ 1) ∧
    (∀ (a : Amb n ≃ₗᵢ[ℝ] Amb n) r,
      P.pass j (rotConfig a r.1, rotConfig a r.2) = P.pass j r) ∧
    smoothBound (P.pass j ∘ splitState) 9 (C * b ^ C) ∧
    (∀ r r', (∀ x, block x ∈ ball (P.centre j) k → r.1 x = r'.1 x) →
      (∀ Y, obsBlock Y ∈ ball (P.centre j) k → r.2 Y = r'.2 Y) →
      P.pass j r = P.pass j r')

/-- The truncated energy error used by the switch; supplied by CompactTruncation. -/
def MoveTruncation {R n : ℕ} [NeZero R] (d : Tests) : Prop :=
  ∀ (q : Config (Site R R) n) x,
    weightedEnergy d.rate q x - d.Ezero q x ≤ d.T / 100

/-- For any sequence of certified spin moves, first exit is excluded by the
uniform per-centre count and exponential tail. P2:L1686–1706.
Temporary path increases are separately bounded by PathRise. -/
def CompactRunningSpin.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    (8 * d.T) ^ (1 / p) < d.τ / 32 →
    ∀ (k N : ℕ) (c₀ : ℝ), 0 < c₀ → ∃ D : ℕ,
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → MoveTruncation (R := R) (n := n) d →
    ∀ (U : Config (Site R R) n → ℝ) (h : ℕ)
      (q : Fin (h + 1) → Config (Site R R) n) (y : Fin h → Site R R),
      Ecut d.rate (q 0) ≤ 3 * d.T →
      (∀ i : Fin h, SpinCertificate d U k D c₀ (y i) (q i.castSucc) (q i.succ)) →
      (∀ x, (Finset.univ.filter fun i => y i = x).card ≤ N) →
      ∀ i, Ecut d.rate (q i) ≤ 5 * d.T

end
end SigmaModel

