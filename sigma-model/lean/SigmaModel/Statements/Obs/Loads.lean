module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Statements.Bg.Polymer.Basic

/-!
# Supports and loads (paper, L1041-L1061)

u.s45.loads and the facts behind d.obs.support, for a torus with any lattice of periods. The load of
a support is the least one (E2), so the bounds of the paper for assigned loads become bounds of a
function. `JoinedSupport` was owned by nobody; the density class needs it, because its supports are
connected.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

open Classical in
/-- **A union of connected supports which hang together is connected** (E2; used at L1096, L1471,
L2070). For a finite selection and for a tuple.
-/
def JoinedSupport.Stmt : Prop :=
  ∀ {P B : Type*} (G : SimpleGraph B) (supp : P → Finset B),
    (∀ p, (G.induce (supp p : Set B)).Connected) →
    (∀ D, Bg.Polymer.connected supp D →
        (G.induce (Bg.Polymer.supportUnion supp D : Set B)).Connected) ∧
      ∀ c, (Bg.Polymer.tupleGraph supp c).Connected →
          (G.induce (Bg.Polymer.tupleSupport supp c : Set B)).Connected

/-- **Size and diameter of a support** (u.s45.loads, L1053-L1054), and the least load is attained.
`C` is absolute. -/
def LoadSize.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] (T : Periods G) (M : ℕ) (P : Finset G), 1 ≤ M →
    1 ≤ T.load M P ∧ T.HasLoad M P (T.load M P) ∧ (∀ h, 1 ≤ h → T.HasLoad M P h → T.load M P ≤ h) ∧
      (P.card : ℝ) ≤ C * M ^ 2 * T.load M P ∧ ∀ x ∈ P, ∀ y ∈ P, (T.graphDist x y : ℝ) ≤ C *
          M * T.load M P

/-- **The load of a union** (u.s45.loads, L1054-L1055): for a finite family of supports which is
connected by intersection, also after widening each support by a fixed multiple `K` of `M`. Uses
`Bg.SupportTour`. -/
def LoadUnion.Stmt : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (G ι : Type) [AddCommGroup G] (T : Periods G) (M : ℕ)
      (P : ι → Finset G) (D : Finset ι)
    (U : Finset G), 1 ≤ M → Bg.Polymer.connected P D → (∀ y ∈ U, ∃ i ∈ D, ∃ x ∈ P i,
        T.graphDist x y ≤ K * M) →
      (T.load M U : ℝ) ≤ C * ∑ i ∈ D, (T.load M (P i) : ℝ)

/-- **Projection of a support to the blocks** (u.s45.loads, L1056-L1061): `P'` lies within `K M'` of
the blocks which meet `P`. The constant does not depend on the side `ℓ`. The rule "raise the load to
`⌈4h/L⌉`" is not needed for least loads. Uses `IndexSpread`. -/
def LoadProjection.Stmt : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (g : StepGrid) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (T : Periods G) (T' : Periods G')
    (M M' : ℕ) (P : Finset G) (P' : Finset G'), g.IsLawful → Periods.IsCoarse g T T' →
        1 ≤ M → 1 ≤ M' → M ≤ 2 * M' →
      (∀ Y ∈ P', ∃ x ∈ P, T'.graphDist (T.blockOf g T' x) Y ≤ K * M') →
        (T'.load M' P' : ℝ) ≤ C * (1 + T.load M P / g.side)

open Classical in
/-- **Small supports** (L1055-L1056). A support which is not the image of a small set of the plane
has load at least `w/(16 M)`: this is the bound of the period discrepancies. The lift of a connected
small support is unique up to a period, so that the torus families can be prescribed on small
supports. -/
def SmallSupport.Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] (T : Periods G) (w : ℝ) (M : ℕ), 1 ≤ M → T.Long w → 4 ≤ w →
    (∀ P : Finset G, P.Nonempty → (¬ ∃ Q : Finset Lattice, IsSmallSet w Q ∧ Q.image T.proj = P) →
        w ≤ 16 * M * T.load M P) ∧
    (∀ Q : Finset Lattice, IsSmallSet w Q → Set.InjOn T.proj (Q : Set Lattice)) ∧
    ∀ Q Q' : Finset Lattice, IsSmallSet w Q → IsSmallSet w Q' → Periods.plane.Connected Q →
        Q.image T.proj = Q'.image T.proj →
      ∃ z, T.proj z = 0 ∧ Q' = Q.image (· + z)

/-- **Small output supports use small inputs** (L1055-L1061, L1995-L2002; G10): the sites of the
blocks of a set of radius `ρ` lie in a ball of radius `ℓ (ρ + 1/√2)`. Hence, if an output support
contains one more layer than the projected input, a small output support has small inputs. This
fails for rotated blocks in the maximum norm. -/
def SmallProjection.Stmt : Prop :=
  ∀ (g : StepGrid), g.IsLawful → ∀ (c : Lattice) (ρ : ℝ), 0 ≤ ρ → ∀ x : Lattice, euclNorm
      (g.index x - c) ≤ ρ →
    g.centreDist x c ≤ g.side * (ρ + 1 / √2)

/-- **The layer around a small output support makes the input small** (L1055-L1061, L1995-L2002),
with an integral centre, as `IsSmallSet` asks. If the blocks of `P` and all their eight neighbours
lie in a ball of radius `w/4`, then `P` lies in a ball of radius `ℓ w/4`. The centre is the site
nearest to the centre of the block `c`. A point of the block `Y`, seen from that site, is `ℓ (Y - c
+ s)` after a rotation with `|s_μ| ≤ 1/2 + 1/(√2 ℓ) ≤ 1`, and `Y - c + s` lies in the convex hull of
the points `Y + z - c`, `z = (±1, ±1)`. -/
def SmallLayerProjection.Stmt : Prop :=
  ∀ (g : StepGrid) (P : Finset Lattice) (c : Lattice) (w : ℝ), g.IsLawful → 2 ≤ g.side →
    (∀ x ∈ P, ∀ z : Lattice, (∀ μ, |z μ| ≤ 1) → 4 * euclNorm (g.index x + z - c) ≤ w) →
      IsSmallSet (g.side * w) P

end SigmaModel
