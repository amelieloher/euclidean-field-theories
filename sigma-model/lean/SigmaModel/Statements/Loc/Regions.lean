module

public import SigmaModel.Defs.Loc.Regions
public import SigmaModel.Statements.Loc.Filling
public import SigmaModel.Statements.Bg.Polymer.TreeJoining

/-! x.s89.regions (L2878-L2884), u.s89.partition (L2897-L2918),
e.loc.tree (L2919-L2930), u.s89.switching (L2932-L2967). -/

@[expose] public section

namespace SigmaModel

/-- Geometry of marked regions, before any density comparison. L2880-L2882 use the endpoint
balls and connect their centres by shortest paths. Distances apply on the wrapped graph. -/
def LocRegionGeometry.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (I : Finset (EdgeOf G)) (m : ℕ), 1 ≤ m →
    let A := locRegions T I m
    (∀ a ∈ A, (locMarksIn T I a).Nonempty ∧
      ∃ E : Finset G, a ⊆ E ∧ T.Connected E ∧
        (E.card : ℝ) ≤ C * (m : ℝ) ^ 2 * (locMarksIn T I a).card) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ x ∈ a, ∀ y ∈ a', 3 * m < T.graphDist x y) ∧
    ∀ e ∈ I, ∃ a ∈ A, e.1 ∈ a ∧ T.tip e ∈ a

/-- Inclusion and exclusion localizes an individual cover label (L2897-L2902).
`touch` is the set of other regions meeting the support and `required` is its assignment set.
This identity is for finite signed sums and uses locality at the fixed filling. -/
def LocCoverIncidences.Stmt : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (weight : Finset A → ℝ)
    (required touch S : Finset A), required ⊆ S →
    weight S = weight (required ∪ (touch ∩ S)) →
    weight S =
      ∑ U ∈ (touch ∩ S).powerset, ∑ V ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - V.card) * weight (required ∪ V)

open Classical in
/-- Two-copy switching with the off-component sums evaluated freely (L2939-L2950).
Apply `LocSwitchGlue.Stmt` in each order and subtract. This finite identity holds for
arbitrary real connected coefficients. -/
def LocSwitching.Stmt : Prop :=
  ∀ {A : Type} [Fintype A] (C₀ C₁ : Finset A → ℝ) (S : Finset A) (a : A), a ∈ S →
    let Z₀ := locPartitionSum C₀
    let Z₁ := locPartitionSum C₁
    Z₁ S * Z₀ (S.erase a) - Z₀ S * Z₁ (S.erase a) =
      ∑ π ∈ locSwitchComponents S a,
        let R := S \ π.1.biUnion id
        Z₁ R * Z₀ R *
          ((∏ U ∈ π.1, C₁ U) * (∏ U ∈ π.2, C₀ U) -
            (∏ U ∈ π.1, C₀ U) * (∏ U ∈ π.2, C₁ U))

end SigmaModel
