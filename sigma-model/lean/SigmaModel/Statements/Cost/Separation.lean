module

public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Defs.Screen.Profiles

/-! u.s1213.count (L4867–L4876, L4911) and the separation step in L6034. These are
finite counts on a square chart, including when the carrier is infinite. -/

@[expose] public section

namespace SigmaModel

/-- u.s1213.count and L6034, for a square of side `S` with `L ^ k ∣ S`. On a square torus take
`t = w = S`; the plane has periods zero. -/
def CostLevelPartition.Stmt : Prop :=
  ∀ (L t w S k : ℕ), 2 ≤ L → 0 < S → L ^ k ∣ S → (t = 0 ∨ S ≤ t) → (w = 0 ∨ S ≤ w) →
  ∀ (a : Site t w), let X := square a S
  (∀ i ≤ k, ∀ x ∈ X, x ∈ costCell a (L ^ i) x ∧ costCell a (L ^ i) x ⊆ X ∧
    costCell a (L ^ i) x ∈ screenTiles X a (L ^ i) ∧
    ∀ y ∈ costCell a (L ^ i) x, costCell a (L ^ i) y = costCell a (L ^ i) x) ∧
  ∀ x ∈ X, ∀ y ∈ X,
    (costLevel a L k x y = none ↔ siteMaxDist x y < 10) ∧
    ∀ i, costLevel a L k x y = some i →
      i ≤ k ∧ costApart a (L ^ i) x y ∧ (i < k → siteMaxDist x y ≤ 12 * L ^ (i + 1)) ∧
      ∀ l ≤ i, ∀ x' ∈ costCell a (L ^ l) x, ∀ y' ∈ costCell a (L ^ l) y,
        costLevel a L k x' y' = some i

/-- The counts of L4870-L4876 and L4911, and the product area of L6034, in the same generality. -/
def CostLevelCount.Stmt : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (t w S k : ℕ), 0 < S → L ^ k ∣ S → (t = 0 ∨ S ≤ t) → (w = 0 ∨ S ≤ w) →
    ∀ (a : Site t w), let X := square a S
    ∀ (E : Finset (Site t w)), E ⊆ X →
      (∀ i < k, ((E ×ˢ X).filter (fun z => costLevel a L k z.1 z.2 = some i)).card ≤
        C * E.card * L ^ (2 * i)) ∧
      (∀ x ∈ X, ∀ y ∈ X, ((costCell a (L ^ k) x ×ˢ costCell a (L ^ k) y).filter
        (fun z => costLevel a L k z.1 z.2 = some k)).card ≤ L ^ (4 * k)) ∧
      ((E ×ˢ X).filter (fun z => costLevel a L k z.1 z.2 = none)).card ≤ 19 ^ 2 * E.card

end SigmaModel
