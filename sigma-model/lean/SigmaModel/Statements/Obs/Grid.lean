module

public import SigmaModel.Defs.Obs.Torus

/-!
# The two grids, paths in a block, folded kernels (paper, L327-L329, L782, L1059-L1061, L6644-L6664)

The ordinary and the inclined grid are the two instances of the grid datum. Every later statement of
this part is made once, for a regular grid. The two statements on folding transport every identity
and bound from the plane to a torus with any lattice of periods.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- **Both grids are regular** (d.obs.law, L763; L6652-L6656, L6663-L6664). One sequence of
constants `A`, depending on the bump only, serves all large sides and both grids. Proof: the
algebraic facts are proved in Lean for the ordinary grid in `Defs/Obs/Grid.lean`; the differences of
the weights are those of a smooth function sampled at spacing `1/ℓ`. An inclined grid needs an even
`L` (L6654, half-integrality); the paper takes `L` to be a power of two. -/
def GridInstances.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∃ (A : ℕ → ℝ) (L₀ : ℕ), ∀ L : ℕ, L₀ ≤ L →
    (ordinaryGrid φ L).IsRegular A ∧ (ordinaryGrid φ L).IsReflective ∧
        (Even L → (inclinedGrid φ L).IsRegular A)

/-- The weights of the ordinary grid are the weights of Definition 2.1 as typed in
`Defs/Observations.lean` (d.obs.law). -/
def OrdinaryWeight.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (L : ℕ), 0 < L → (∀ x : Lattice, x ∈ (ordinaryGrid φ L).block ↔ ∀ μ,
      0 ≤ x μ ∧ x μ < L) ∧
    ∀ k : Fin L × Fin L, (ordinaryGrid φ L).weight ![((k.1 : ℕ) : ℤ), ((k.2 : ℕ) : ℤ)] =
        obsWeight φ L k

/-- **Blocks of nearby sites are near** (L892, L1056-L1058, L1247), a fact used for chains, for the
projection of loads and for the parent spins of neighbours. `𝖶/ℓ` is an isometry, and rounding costs
at most one per axis. -/
def IndexSpread.Stmt : Prop :=
  ∀ g : StepGrid, g.IsLawful → ∀ x y : Lattice,
    (stepNorm (g.index x - g.index y) : ℝ) ≤ 4 * (1 + euclNorm (x - y) / g.side) ∧
      g.centreDist x (g.index x) ≤ g.side ∧
      ∀ Y Z : Lattice, √((g.centre Y 0 - g.centre Z 0) ^ 2 + (g.centre Y 1 - g.centre Z 1) ^ 2) =
        g.side * euclNorm (Y - Z)

/-- `z` lies on the coordinate path from `x` to `y` which first goes in direction `0`, or on the one
which first goes in direction `1` (L1072, L1284, L6861). -/
def OnCoordPath (first : Fin 2) (x y z : Lattice) : Prop :=
  (z (1 - first) = x (1 - first) ∧ z first ∈ Set.uIcc (x first) (y first)) ∨
    (z first = y first ∧ z (1 - first) ∈ Set.uIcc (x (1 - first)) (y (1 - first)))

open Classical in
/-- **Coordinate paths between sampled sites stay in the block and use each site rarely**
(L1284-L1285, L6861-L6865), a step of l.obs.energy. For two independent sites with the weights `Q`,
the path meets a given site with probability at most `C/ℓ`. -/
def SampledPaths.Stmt : Prop :=
  ∀ A : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ g : StepGrid, g.IsRegular A → ∀ i : Fin 2,
    (∀ x y z, g.weight x ≠ 0 → g.weight y ≠ 0 → OnCoordPath i x y z → z ∈ g.block) ∧
    ∀ z, ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
        (if OnCoordPath i x y z then 1 else 0) ≤ C / g.side

/-- **Folding commutes with products** (L782, "we sum translates to periodise", L1011). The group
`Γ` is the group of periods; the kernels are invariant, and the fibres of the two projections are
the orbits of `Γ`. No freeness is needed. -/
def FoldProduct.Stmt : Prop :=
  ∀ (Γ X Y Z X' Y' Z' : Type) [AddGroup Γ] [AddAction Γ X] [AddAction Γ Y] [AddAction Γ Z]
      (liftX : X' → X)
    (liftY : Y' → Y) (projY : Y → Y') (projZ : Z → Z') (A : X → Y → ℝ) (B : Y → Z → ℝ),
    (∀ y, projY (liftY y) = y) → (∀ y₁ y₂, projY y₁ = projY y₂ ↔ ∃ γ : Γ, γ +ᵥ y₁ = y₂) →
    (∀ z₁ z₂, projZ z₁ = projZ z₂ ↔ ∃ γ : Γ, γ +ᵥ z₁ = z₂) →
    (∀ (γ : Γ) y z, B (γ +ᵥ y) (γ +ᵥ z) = B y z) →
    (∀ x, Summable fun p : Y × Z => ‖A x p.1 * B p.1 p.2‖) → (∀ x, Summable fun y => ‖A x y‖) →
    (∀ y, Summable fun z => ‖B y z‖) →
    foldKernel liftX projZ (kerMul A B) = kerMul (foldKernel liftX projY A)
        (foldKernel liftY projZ B)

/-- **Folding keeps exponential row and column sums** (L782, L1011). Every distance of the torus is
at most the distance of any two lifts. `Γ` acts freely on the rows. -/
def FoldBound.Stmt : Prop :=
  ∀ (Γ X Y X' Y' : Type) [AddGroup Γ] [AddAction Γ X] [AddAction Γ Y] (liftX : X' → X) (projX : X →
      X') (projY : Y → Y')
    (A : X → Y → ℝ) (d : X → Y → ℝ) (d' : X' → Y' → ℝ) (a r c : ℝ),
    0 ≤ a → (∀ x, projX (liftX x) = x) → (∀ x₁ x₂, projX x₁ = projX x₂ ↔ ∃ γ : Γ, γ +ᵥ x₁ = x₂) →
    (∀ y₁ y₂, projY y₁ = projY y₂ ↔ ∃ γ : Γ, γ +ᵥ y₁ = y₂) → Function.Surjective projY →
    (∀ (γ : Γ) (x : X), γ +ᵥ x = x → γ = 0) → (∀ (γ : Γ) x y, A (γ +ᵥ x) (γ +ᵥ y) = A x y) →
    (∀ x y, d' (projX x) (projY y) ≤ d x y) → KernelLe d a A r c →
    KernelLe d' a (foldKernel liftX projY A) r c

end SigmaModel
