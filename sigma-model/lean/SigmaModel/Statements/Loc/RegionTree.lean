module

public import SigmaModel.Defs.Loc.RegionTree
public import SigmaModel.Statements.Loc.Regions

/-! x.s89.regions (L2878-L2884), u.s89.partition (L2897-L2918), e.loc.tree (L2919-L2930). -/

@[expose] public section

namespace SigmaModel

/-- Simultaneous local fillings preserve the original boundaries. The retained fields have long
bonds exactly where the unfilled field has long bonds in a retained region. This uses
`LocRegionGeometry.Stmt` and `LocFill.Stmt`. Strict tests appear in the conclusion of L2884. -/
def LocRegionFilling.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (t w m : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → 1 ≤ m →
    ∀ ε u : ℝ, 0 < ε → ε ≤ ε₀ → ε ≤ 1 → 0 < u →
    4 ≤ ε * u * m → 1 ≤ (min t w : ℝ) * ε * u →
    let T := Periods.square t w
    ∀ base : Config (Site t w) n,
    let A := locRegions T (locMarks T base ε u) m
    ∃ fill : Finset (Site t w) → Config (Site t w) n → Config (Site t w) n,
      (∀ a ∈ A, Measurable (fill a) ∧
        ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a)) ∧
      ∀ q, LocRegionNear base q ε u →
        (∀ a ∈ A, T.IsShortFilling a u q (fill a q)) ∧
        ∀ S ⊆ A, ∀ R : List (Finset (Site t w)),
          (∀ a, a ∈ R ↔ a ∈ A ∧ a ∉ S) →
          ∀ e, u < ‖T.diff (locFillOutside fill R q) e‖ ↔
            u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a

open Classical in
/-- Connected expansion on a common list of labelled component trees. Port the finite
inclusion–exclusion in `LocCoverIncidences.Stmt` and use `Bg.UrsellGraphExpansion.Stmt`
and `Bg.UrsellTree.Stmt`. The coefficient sum over trees is local on `locTreeReadout`.
This is an algebraic identity on finite sets and uses no conditional integrals. -/
def LocCoverPartition.Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (n M m : ℕ), 3 ≤ n →
    ∀ (u ε ω : ℝ), 0 < u → 0 < ε → ε ≤ 1 → 1 ≤ m →
    ∀ (K : WeightFamily ℝ n G), K.IsRegular T M u 64 ω → ∀ base : Config G n,
    let A := locRegions T (locMarks T base ε u) m
    ∀ (fill : Finset G → Config G n → Config G n),
    (∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a)) →
    (∀ q, LocRegionNear base q ε u → ∀ a ∈ A, T.IsShortFilling a u q (fill a q)) →
    let vertices := locTreeVertices A
    let graph := SimpleGraph.fromRel (locTreeOverlap (G := G))
    ∃ coeff : Finset (LocTreeVertex G) → Config G n → ℝ,
      (∀ D ⊆ vertices, ∀ q q', LocRegionNear base q ε u → LocRegionNear base q' ε u →
        Set.EqOn q q' (locTreeReadout T A D) → coeff D q = coeff D q') ∧
      (∀ D ⊆ vertices, ∀ q, LocRegionNear base q ε u →
        |coeff D q| ≤ (Bg.Polymer.spanningTreeCount (graph.induce (D : Set _)) : ℝ) *
          ∏ v ∈ D, match v with
            | .inl _ => 1
            | .inr l => locWeightSup K l.1.1 l.1.2) ∧
      ∀ q, LocRegionNear base q ε u → ∀ S ⊆ A,
        let C := fun U => ∑ D ∈ vertices.powerset.filter (fun D => locTreeRegions D = U), coeff D q
        locRegionCover T K u A fill q S = locPartitionSum C S

/-- Weighted tree bound (L2919-L2930). The one-child test follows from the support tour and
the site-sum budget in `WeightFamily.IsRegular`, using the finite-set half of
`Bg.TreeJoining.Stmt`. Summation is over the complete finite common list. -/
def LocCoverTree.Stmt : Prop :=
  ∀ C_M : ℝ, 0 < C_M → ∃ A₀ b₀ : ℝ, 1 < A₀ ∧ 1 < b₀ ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (n M : ℕ), 3 ≤ n →
    ∀ b u ω : ℝ, b₀ ≤ b → 0 < u → (M : ℝ) ≤ C_M * Real.log b ^ 2 →
    ω ≤ Real.exp (-(Real.log b) ^ 100) →
    ∀ (K : WeightFamily ℝ n G), K.IsRegular T M u 64 ω →
    ∀ I : Finset (EdgeOf G), let A := locRegions T I ⌈b ^ 2⌉₊
    ∀ a ∈ A, locTreeSum A a (fun v => match v with
      | .inl R => Real.exp (-A₀ * R.card)
      | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2) ≤ 1 / 4

end SigmaModel
