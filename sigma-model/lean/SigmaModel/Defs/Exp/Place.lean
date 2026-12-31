module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Defs.Obs.Energy

/-!
# Places, neighbourhoods and truncation (paper, L1206-L1208, L1226-L1236, L1471-L1477)

Distances to marks and the truncation of the kernels are measured between midpoints of bonds and
centres of blocks. These are invariant under the quarter turn about the centre of a block (and under
the exchange of the axes on a reflective grid). The output families have to respect the square
symmetries exactly (L1093), for smooth terms and for covers; so every geometric choice of Section 5
is invariant. Base points of bonds, as in `StepOps.trunc` and `NearMarks`, are not.

A place is a point of `ℤ²` in doubled fine coordinates: twice the midpoint of a fine bond, twice the
centre of a block, and so on. On a torus a place is taken modulo twice the periods.

Neighbourhoods of blocks are Euclidean balls of blocks. `wide g T' M t P` contains all blocks within
`t M` fine units of `P` and one further layer (L1471). It depends on the geometry only.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-! ### Places -/

/-- Twice the midpoint of a bond of the plane. -/
def edgePlace (e : EdgeOf Lattice) : Lattice := fun μ => 2 * e.1 μ + unitStep e.2 μ

namespace StepGrid

variable (g : StepGrid)

/-- Twice the centre of a block. -/
def blockPlace (Y : Lattice) : Lattice := fun μ => g.twiceCentre μ + 2 * (g.mat *ᵥ Y) μ

/-- Twice the midpoint of a bond between two blocks, in fine coordinates. -/
def coarsePlace (f : EdgeOf Lattice) : Lattice := fun μ => g.twiceCentre μ +
    (g.mat *ᵥ edgePlace f) μ

/-- Twice the centre of the plaquette of blocks with corners `Y` and `Y + (1,1)`. -/
def plaquettePlace (Y : Lattice) : Lattice :=
  fun μ => g.twiceCentre μ + (g.mat *ᵥ fun ν => 2 * Y ν + 1) μ

end StepGrid

/-- The distance of two places of the plane, in fine units. -/
noncomputable def placeDist (a b : Lattice) : ℝ := euclNorm (a - b) / 2

open Classical in
/-- The kernels `𝖤, 𝖤', 𝖬, 𝖭` truncated at distance `s` in fine units, `C, P, Q` unchanged
(L1206-L1208). This is `StepOps.trunc` with distances which respect the square symmetries. -/
noncomputable def StepOps.cut (O : StepOps Lattice Lattice) (g : StepGrid) (s : ℝ) :
    StepOps Lattice Lattice where
  cov := O.cov
  pred := O.pred
  avg := O.avg
  root e f := if placeDist (edgePlace e) (edgePlace f) ≤ s then O.root e f else 0
  root' e f := if placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ s then O.root' e f else 0
  isoM ρ r := if placeDist (Sum.elim (fun ρ => edgePlace ρ.2) g.blockPlace ρ) (g.coarsePlace r.2) ≤
    s
    then O.isoM ρ r else 0
  isoN h r := if placeDist (Sum.elim (fun h => g.coarsePlace h.2) g.plaquettePlace h)
    (g.coarsePlace r.2) ≤ s then O.isoN h r else 0

namespace Periods

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The distance of two places modulo the periods. For fine sites `x, y` with places `2x, 2y` it is
`T.dist x y`. -/
noncomputable def placeDist (T : Periods G) (a b : Lattice) : ℝ :=
  ⨅ z : {z : Lattice // T.proj z = 0}, euclNorm (a - b + 2 • (z : Lattice)) / 2

/-- The place of a site of the torus. -/
def sitePlace (T : Periods G) (x : G) : Lattice := 2 • T.lift x

/-- The place of a bond of the torus. -/
def bondPlace (T : Periods G) (e : EdgeOf G) : Lattice := edgePlace (T.lift e.1, e.2)

end Periods

/-- The place of a row of the affine field, or of a profile: a fine bond or a block. -/
def rowPlace {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (g : StepGrid) (T : Periods G)
    (T' : Periods G') : EdgeOf G ⊕ G' → Lattice :=
  Sum.elim T.bondPlace fun Y => g.blockPlace (T'.lift Y)

/-- The place of a mark: a fine bond, a block, or a bond of blocks. -/
def markPlace {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (g : StepGrid) (T : Periods G)
    (T' : Periods G') : Mark G G' → Lattice :=
  Sum.elim T.bondPlace
    (Sum.elim (fun Y => g.blockPlace (T'.lift Y)) fun f => g.coarsePlace (T'.lift f.1, f.2))

/-- The place `a` is within distance `ρ` of the marks `m`, in fine units (L1229-L1236): `3M` for
fixed spins, `5M/2` for the terms which are not selected, `5M` for assigned terms, `8M` for assigned
squares, `14M` for assigned profiles. -/
def IsNear {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (g : StepGrid) (T : Periods G)
    (T' : Periods G') (m : Finset (Mark G G')) (ρ : ℝ) (a : Lattice) : Prop :=
  ∃ k ∈ m, T.placeDist a (markPlace g T T' k) ≤ ρ

/-! ### Sets of blocks and their sites -/

open Classical in
/-- The points of the plane in a closed Euclidean ball. -/
noncomputable def planeBall (c : Lattice) (ρ : ℝ) : Finset Lattice :=
  (Finset.Icc (fun μ => c μ - ⌈ρ⌉₊) fun μ => c μ + ⌈ρ⌉₊).filter fun z => euclNorm (z - c) ≤ ρ

section Blocks

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- All blocks within `t M` fine units of the blocks `P`, with a margin of three blocks (L1471). -/
noncomputable def wide (g : StepGrid) (T' : Periods G') (M : ℕ) (t : ℝ)
    (P : Finset G') : Finset G' :=
  P.biUnion fun Y => (planeBall (T'.lift Y) (t * M / g.side + 3)).image T'.proj

open Classical in
/-- The bonds with both ends in `P`: the graph of a support contains all of them (L1471). -/
noncomputable def Periods.bondsIn (T : Periods G) (P : Finset G) : Finset (EdgeOf G) :=
  (P ×ˢ Finset.univ).filter fun e => T.tip e ∈ P

open Classical in
/-- The plaquettes, given by their lower left corners, with all four corners in `P`. -/
noncomputable def Periods.plaquettesIn (T : Periods G) (P : Finset G) : Finset G :=
  P.filter fun Y => Y + T.step 0 ∈ P ∧ Y + T.step 1 ∈ P ∧ Y + T.step 0 + T.step 1 ∈ P

open Classical in
/-- The sites of a set of blocks. -/
noncomputable def sitesOf (g : StepGrid) (T : Periods G) (T' : Periods G')
    (B : Finset G') : Finset G :=
  B.biUnion fun Y => g.block.image (T.siteOf g T' Y)

open Classical in
/-- The blocks which meet a set of sites. -/
noncomputable def blocksOf (g : StepGrid) (T : Periods G) (T' : Periods G')
    (P : Finset G) : Finset G' :=
  P.image (T.blockOf g T')

/-- The blocks at the ends of a fine bond, each with weight one half: a bond is no nearer to one of
its ends ("averaging ties", L1752). -/
noncomputable def endWeight (g : StepGrid) (T : Periods G) (T' : Periods G') (e : EdgeOf G)
    (o : G') :
    ℝ := by
  classical exact ((if T.blockOf g T' e.1 = o then 1 else 0) +
    if T.blockOf g T' (T.tip e) = o then 1 else 0) / 2

/-- The same for a bond of blocks. -/
noncomputable def coarseEndWeight (T' : Periods G') (f : EdgeOf G') (o : G') : ℝ := by
  classical exact ((if f.1 = o then 1 else 0) + if T'.tip f = o then 1 else 0) / 2

/-- The same for the four corners of a plaquette. -/
noncomputable def cornerWeight (T' : Periods G') (Y o : G') : ℝ := by
  classical exact ((if Y = o then 1 else 0) + (if Y + T'.step 0 = o then 1 else 0) +
    (if Y + T'.step 1 = o then 1 else 0) + if Y + T'.step 0 + T'.step 1 = o then 1 else 0) / 4

end Blocks

open Classical in
/-- The sites of both coordinate paths between two points of the plane (L1048, L1072), the boundary
of the coordinate rectangle. -/
noncomputable def pathSites (x z : Lattice) : Finset Lattice :=
  (Finset.Icc (x ⊓ z) (x ⊔ z)).filter fun y => y 0 = x 0 ∨ y 0 = z 0 ∨ y 1 = x 1 ∨ y 1 = z 1

/-- The sites of the paths from the ends of the bond `e` to the ends of the bond `f`. -/
noncomputable def bondPathSites (e f : EdgeOf Lattice) : Finset Lattice :=
  pathSites e.1 f.1 ∪ pathSites e.1 (f.1 + unitStep f.2) ∪ pathSites (e.1 + unitStep e.2) f.1 ∪
    pathSites (e.1 + unitStep e.2) (f.1 + unitStep f.2)

end SigmaModel
