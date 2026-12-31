module

public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Defs.Compact.Moves

/-!
# l.cpt.changes/count, u.cpt.initial-count (P2:L1241–1253, L1600–1604)

A move has a designated centre and support in its radius-k square.
The count is over finite sequences of arbitrary length, including small tori.
-/

@[expose] public section

open SigmaModel.Compact
namespace SigmaModel

/-- The local scalar potential of Step 4, with the weighted centering.
Its bound and decrement are uniform in the torus side. -/
def CompactReflectionPotential.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ (k s₀ : ℕ) (c₀ : ℝ), 0 < c₀ →
    ∃ (m : ℕ) (v D : ℝ), 2 ≤ m ∧ 0 < v ∧ 0 < D ∧
    ∀ (R : ℕ) [NeZero R], 100 * m ≤ R →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ G : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C c G → IncrementMatch true τ C agr s₀ G G →
    ∀ x : Site R R,
      let H := fun q => ((m : ℝ) ^ 2)⁻¹ *
        ∑ z : Site R R, Real.exp (-v * siteDist z x) * centeredReflection G q z m
      (∀ q ∈ chart (τ / 8), |H q| ≤ D) ∧
      ∀ (y : Site R R) (q q' : Config (Site R R) n),
        q ∈ chart (τ / 8) → q' ∈ chart (τ / 8) →
        (∀ z ∉ ball y k, q z = q' z) → G q' - G q ≤ -c₀ →
        H q' - H q ≤ -(c₀ / 4) * Real.exp (-v * siteDist y x)

/-- Packing at bounded volume, independent of the energy offset. P2:L1249–1253. -/
def CompactSmallPeriodCount.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (Rmax : ℕ) (C c c₀ τ : ℝ),
    0 < C → 0 < c → 0 < c₀ → 0 < τ → τ < 1 →
    ∃ N : ℕ, ∀ (R : ℕ) [NeZero R], 3 ≤ R → R ≤ Rmax →
    ∀ G : Config (Site R R) n → ℝ, IsRegularEnergy τ C c G →
    ∀ (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n),
      (∀ i, q i ∈ chart (τ / 8)) →
      (∀ i : Fin h, G (q i.succ) - G (q i.castSucc) ≤ -c₀) → h ≤ N

/-- P2:L1175, L1241–1253. The radius and required drop precede the uniform count. -/
def CompactEnergyMoveCount.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c agr τ : ℝ,
    0 < C → 0 < c → 0 < agr → 0 < τ → τ < 1 →
    ∀ (s₀ k : ℕ) (c₀ : ℝ), 0 < c₀ → ∃ N : ℕ,
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ G : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C c G → IncrementMatch true τ C agr s₀ G G →
    ∀ (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n) (y : Fin h → Site R R),
      (∀ i, q i ∈ chart (τ / 8)) →
      (∀ i : Fin h, G (q i.succ) - G (q i.castSucc) ≤ -c₀ ∧
        ∀ z ∉ ball (y i) k, q i.succ z = q i.castSucc z) →
      ∀ x : Site R R, (Finset.univ.filter fun i => y i = x).card ≤ N

/-- The initial energy is the literal nearest-neighbour energy at unit strength.
No short-chord chart is used. P2:L1600–1604. -/
def CompactInitialMoveCount.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (k : ℕ) (c₀ : ℝ), 0 < c₀ → ∃ N : ℕ,
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n) (y : Fin h → Site R R),
      (∀ i : Fin h, torusEnergy 1 (q i.succ) - torusEnergy 1 (q i.castSucc) ≤ -c₀ ∧
        ∀ z ∉ ball (y i) k, q i.succ z = q i.castSucc z) →
      ∀ x : Site R R, (Finset.univ.filter fun i => y i = x).card ≤ N

end SigmaModel
