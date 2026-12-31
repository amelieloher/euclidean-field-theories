module

public import SigmaModel.Statements.Cluster.Expansion
public import SigmaModel.Statements.Bg.Lattice.TorusPaths

/-!
# Sparse centres and selected chains
u.s1415.chains, L6179–L6190, with the box separation at L6159–L6162.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- u.s1415.chains, L6179. Inputs: Bg.TorusPaths.Stmt and siteMaxDist.
This includes the empty set and works for translated and wrapped balls. -/
def ScreenSparseCentres.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 3 ≤ a → 3 ≤ b →
    ∀ C : Finset (Site a b), ∃ A ⊆ C,
      (∀ v ∈ A, ∀ z ∈ A, v ≠ z → 16 ≤ siteMaxDist v z) ∧
      (∀ x ∈ C, ∃ v ∈ A, siteMaxDist x v ≤ 15) ∧ C.card ≤ 31 ^ 2 * A.card

/-- u.s1415.chains, L6181–L6185. Inputs: ScreenSparseCentres.Stmt,
ScreenSelectionWeight.Stmt and ScreenBadVertexBound from u.s1415.badprob.
The base probability law may include initial labels. A dominating measurable
bad event is enough. The independent uniforms are integrated in the product law. -/
def ScreenAllSelected.Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (a b : ℕ) [NeZero a] [NeZero b],
    3 ≤ a → 3 ≤ b → ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : Ω → Site a b → ℝ) (bad : Ω → Site a b → Prop) (γ δ : ℝ≥0∞),
    ScreenBadVertexBound μ siteMaxDist bad δ →
    (∀ v, Measurable (fun q => p q v)) →
    (∀ q v, 0 ≤ p q v ∧ p q v ≤ 1) →
    (∀ q v, ¬ bad q v → ENNReal.ofReal (p q v) ≤ γ) →
    γ + δ ≤ (1 / 50 : ℝ≥0∞) ^ (31 ^ 2 : ℕ) →
    ∀ C : Finset (Site a b),
      let A := {z : Ω × (Site a b → ℝ) | C ⊆ screenSelected (p z.1) z.2}
      MeasurableSet A ∧ (μ.prod (screenUniforms (Site a b))) A ≤ (1 / 50) ^ C.card

/-- u.s1415.chains, L6186. Inputs: screenUnitBall and Bg.TorusPaths.Stmt.
Each new centre is within distance two of its predecessor. -/
def ScreenChainCount.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 3 ≤ a → 3 ≤ b →
    ∀ (x : Site a b) (m : ℕ), 0 < m →
      Nat.card {c : Fin m → Site a b //
        ∃ y, IsScreenChain screenUnitBall Finset.univ c x y} ≤ 9 * 25 ^ (m - 1)

/-- u.s1415.chains, L6186–L6188. Inputs: ScreenGridCells.Stmt and
Bg.TorusPaths.Stmt. The shared-corner case uses the nearby-cell bound at L6190. -/
def ScreenChainReach.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 3 ≤ a → 3 ≤ b →
    ∀ (J : Finset (Site a b)) (x y : Site a b),
      (x ≠ y → screenConnected screenUnitBall J x y →
        ∃ (m : ℕ) (c : Fin m → Site a b), IsScreenChain screenUnitBall J c x y) ∧
      ∀ (m : ℕ) (c : Fin m → Site a b), IsScreenChain screenUnitBall J c x y →
        siteMaxDist x y ≤ 2 * m

/-- u.s1415.chains and u.s1415.badlocal, L6159–L6162 and L6186–L6188.
Inputs: ScreenGridCells.Stmt, ScreenChainReach.Stmt and Bg.TorusPaths.Stmt.
The distance-sixteen separation applies to actual fine sites of both boxes. -/
def ScreenChainGeometry.Stmt : Prop :=
  ∀ (a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    ScreeningTorus a b S t w → ∀ o : Site t w,
    (∀ v z : Site a b, siteMaxDist (screenVertex o S v) (screenVertex o S z) =
      S * siteMaxDist v z) ∧
    (∀ (v z : Site a b), 16 ≤ siteMaxDist v z →
      ∀ x ∈ screenBox S (screenVertex o S v),
      ∀ y ∈ screenBox S (screenVertex o S z), 6 * S ≤ siteMaxDist x y) ∧
    ∀ (x y : Site t w) (v z : Site a b), v ∈ screenCorners (screenOwner a b o S x) →
      z ∈ screenCorners (screenOwner a b o S y) → ∀ m : ℕ, siteMaxDist v z ≤ 2 * m →
      siteDist x y ≤ 2 * siteMaxDist x y ∧ siteDist x y ≤ 4 * (m + 1) * S

end SigmaModel
