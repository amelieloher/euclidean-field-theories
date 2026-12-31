module

public import Mathlib.Analysis.Complex.Basic
public import SigmaModel.Defs.Density
public import SigmaModel.Defs.Obs.Edges

/-!
# Regular densities on a torus with any lattice of periods (paper, L1032-L1094, L2771-L2783, L6955)

The class of Definition 4.6 for one density on a torus `T`. It is more general than the class of
`Defs/Density.lean`, which serves the statement of Theorem B:

* any lattice of periods in place of a square torus, with the bulk families on the plane;
* a set `sym` of square symmetries, all eight for the ordinary grid and the four quarter turns for
  an inclined one;
* values in `𝕜 = ℝ` or `ℂ`, the number `r` of derivatives, the exponent `s` and the two amplitudes
  as parameters.

The formulas on the plane (`polyGraph`, `surrogate`, `bondDist`, …) are those of
`Defs/Density.lean`. The load, the test for small supports by Euclidean balls, and the joint
smoothness of the smooth errors (field `smooth`) are the same in both files. The class of
`Defs/Density.lean` is the case `T = Periods.square w w`, `sym = univ`, `𝕜 = ℝ`, `r = 8`, with the
bulk part transported by `BulkPart.toBulkData` (`SquareDensityClass` in
`Statements/Obs/Density.lean`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- A site of the plane of `Defs/Density.lean` as a lattice point. -/
def toLattice (x : Site 0 0) : Lattice := ![coordInt x.1, coordInt x.2]

/-- A lattice point as a site of the plane of `Defs/Density.lean`. -/
def toPlane (x : Lattice) : Site 0 0 := (Int.cast (x 0), Int.cast (x 1))

/-- The four quarter turns among the codes of `sqMap`. -/
def turnCodes : Finset (Bool × Bool × Bool) :=
  {(false, false, false), (true, true, false), (false, true, true), (true, false, true)}

/-- The geometry of a sequence of levels with the roots `ε i`. -/
def StepGeometry.ofRoots (c₀ d R : ℝ) (ε : ℕ → EdgeCoef) : StepGeometry where
  c₀ := c₀
  dStar := d
  rStar := R
  edge i y μ ν := ε i (toLattice y) μ ν

/-! ### Polynomial terms for a set of symmetries -/

section Poly

variable {n : ℕ}

/-- `polyTerm` with the average over `sym` (L1063-L1071, L6826-L6835). -/
noncomputable def polyTermOn (sym : Finset (Bool × Bool × Bool)) {h : ℕ} (r : Fin h →
    Site 0 0 × Site 0 0)
    (o : Site 0 0) (q : Config (Site 0 0) n) : ℝ :=
  (∑ g ∈ sym, ∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1))
      (tangAt q o (o + sqMap g (r i).2))) / sym.card -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) * unitSquare q o else 0

/-- `polyGraph` with the images under `sym` (L1072). -/
def polyGraphOn (sym : Finset (Bool × Bool × Bool)) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (o : Site 0 0) :
    Finset (Bond 0) :=
  (sym.biUnion fun g => Finset.univ.biUnion fun i =>
      pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2)) ∪
    Finset.univ.biUnion fun i => pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i)

end Poly

/-! ### Configurations, bonds and supports on a torus -/

namespace Periods

variable {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)

/-- The other end of a bond. -/
def tip (e : EdgeOf G) : G := e.1 + T.step e.2

/-- The difference `∇_e q`. -/
def diff (q : Config G n) (e : EdgeOf G) : Amb n := (q (T.tip e) : Amb n) - q e.1

/-- The image on the torus of a bond of the plane. -/
def projEdge (e : EdgeOf Lattice) : EdgeOf G := (T.proj e.1, e.2)

/-- The lift of a bond, in the plane of `Defs/Density.lean`. -/
def liftBond (e : EdgeOf G) : Bond 0 := (toPlane (T.lift e.1), e.2)

/-- The periodic extension, on the plane of `Defs/Density.lean`. -/
def extend (q : Config G n) : Config (Site 0 0) n := fun x => q (T.proj (toLattice x))

/-- `X ∩ D_u = ∅` (L1039). -/
def Short (u : ℝ) (X : Finset (EdgeOf G)) (q : Config G n) : Prop := ∀ e ∈ X, ‖T.diff q e‖ ≤ u

open Classical in
/-- The sites of a graph. -/
noncomputable def sites (X : Finset (EdgeOf G)) : Finset G := X.image Prod.fst ∪ X.image T.tip

/-- Two sites are neighbours. -/
def Adj (x y : G) : Prop := ∃ μ, y = x + T.step μ ∨ x = y + T.step μ

/-- `P` is connected by lattice bonds inside `P`. -/
def Connected (P : Finset G) : Prop := ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => b ∈ P ∧
    T.Adj a b) x y

/-- Graph distance on the torus: `siteDist` of `Defs/Spins.lean` for a square torus. -/
noncomputable def graphDist (x y : G) : ℕ := sInf {m | ∃ z, T.proj z = y - x ∧ stepNorm z = m}

/-- `P` lies within `M` of a lattice walk of length at most `M h` (L1047), as in `HasLoad`. -/
def HasLoad (M : ℕ) (P : Finset G) (h : ℕ) : Prop :=
  ∃ c : ℕ → G, (∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1) ∧ ∀ x ∈ P, ∃ i ≤ M * h,
      T.graphDist x (c i) ≤ M

/-- The least load `h ≥ 1` which the support allows. -/
noncomputable def load (M : ℕ) (P : Finset G) : ℕ := sInf {h | 1 ≤ h ∧ T.HasLoad M P h}

end Periods

/-- A finite set of the plane is small for periods of length at least `w`: it lies in a Euclidean
ball of radius `w/4`. -/
def IsSmallSet (w : ℝ) (P : Finset Lattice) : Prop := ∃ c : Lattice, ∀ x ∈ P, 4 *
    euclNorm (x - c) ≤ w

/-! ### The families -/

section Families

variable (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G : Type)

/-- Smooth errors: a function for each anchor, support and graph. -/
abbrev TermFamily : Type := G → Finset G → Finset (EdgeOf G) → Config G n → 𝕜

/-- Signed weights: a function for each support and each set of assigned bonds. -/
abbrev WeightFamily : Type := Finset G → Finset (EdgeOf G) → Config G n → 𝕜

end Families

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

/-- The configuration `q_x ↦ exp(∑_j z_j A_{j,x}) q_x` of L1076. -/
noncomputable def rotateSpins {ι : Type*} {m : ℕ} (A : Fin m → ι → Skew n) (z : Fin m → ℝ)
    (q : Config ι n) :
    Config ι n := fun x => skewRot (∑ j, z j • A j x) (q x)

/-- `[f] ≤ N` for the norm of L1074-L1078 at the anchor `o`, with derivatives through order `r`: the
suprema of the mixed derivatives over spins with chords below `4u` on `X` have sum at most `N`. -/
def Periods.JetLe (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (X : Finset (EdgeOf G)) (f : Config G n →
    𝕜) (N : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∑ m ∈ Finset.range (r + 1), a m ≤ N ∧ ∀ m ≤ r, ∀ q, (∀ e ∈ X, ‖T.diff q e‖ < 4 * u) →
    ∀ A : Fin m → G → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * (1 +
          (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z q)) 0 fun j => Pi.single j 1‖ ≤ a m

/-- The conditions on the smooth errors (L1074-L1079, L1090): `M` the length unit, `r` the number of
derivatives, `s` the exponent of the loads, `δ` the amplitude. -/
structure TermFamily.IsRegular (F : TermFamily 𝕜 n G) (T : Periods G) (r M : ℕ)
    (u s δ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- the anchor lies in the graph, the graph in the support, and the support is connected -/
  supp : ∀ o P X, F o P X ≠ 0 → o ∈ T.sites X ∧ T.sites X ⊆ P ∧ T.Connected P
  /-- `f_X` uses only `X` -/
  isLocal : ∀ o P X, DependsOn (F o P X) (T.sites X : Set G)
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ o P X (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F o P X (rotConfig g q) = F o P X q
  /-- joint smoothness in the spins of `X`, along every finite family of rotations (`AmbientSmooth`)
  -/
  smooth : ∀ o P X q, (∀ e ∈ X, ‖T.diff q e‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → G → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => F o P X (rotateSpins A z q)) 0
  /-- the weighted sum over the terms at one anchor -/
  bound : ∃ N : G → Finset G → Finset (EdgeOf G) →
      ℝ, (∀ o P X, T.JetLe r u o X (F o P X) (N o P X)) ∧
    ∀ o (S : Finset (Finset G × Finset (EdgeOf G))), ∑ p ∈ S, Real.exp (s * T.load M p.1) *
        N o p.1 p.2 ≤ δ

/-- The conditions on the signed weights (L1088, L1091), with exponent `s` and amplitude `κ`. -/
structure WeightFamily.IsRegular (K : WeightFamily 𝕜 n G) (T : Periods G) (M : ℕ)
    (u s κ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- measurability -/
  measurable : ∀ P J, Measurable (K P J)
  /-- `k_α` uses only the spins of its support -/
  isLocal : ∀ P J, DependsOn (K P J) (P : Set G)
  /-- where the weight is not zero, `J_α` is nonempty, lies in the connected support and consists of
  long bonds -/
  active : ∀ P J q, K P J q ≠ 0 → J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J,
      u < ‖T.diff q e‖
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ P J (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, K P J (rotConfig g q) = K P J q
  /-- the weighted sum over the supports which contain one site -/
  bound : ∃ N : Finset G → Finset (EdgeOf G) → ℝ, (∀ P J q, ‖K P J q‖ ≤ N P J) ∧
    ∀ x (S : Finset (Finset G × Finset (EdgeOf G))), (∀ p ∈ S, x ∈ p.1) →
      ∑ p ∈ S, Real.exp (s * T.load M p.1) * N p.1 p.2 ≤ κ

/-- The part of a density which is common to all periods, besides the polynomials. -/
structure BulkPart (𝕜 : Type) [RCLike 𝕜] (n : ℕ) where
  /-- `v_i^vol` -/
  vol : 𝕜
  /-- the smooth errors on the plane -/
  smooth : TermFamily 𝕜 n Lattice
  /-- the signed weights on the plane -/
  cover : WeightFamily 𝕜 n Lattice

/-- The same data on the plane of `Defs/Density.lean`. -/
def BulkPart.toBulkData (D : BulkPart ℝ n) : BulkData n where
  vol := D.vol
  smooth o P X q := D.smooth (toLattice o) (P.image toLattice)
    (X.image fun e => (toLattice e.1, e.2)) fun x => q (toPlane x)
  cover P X q := D.cover (P.image toLattice) (X.image fun e => (toLattice e.1, e.2))
    fun x => q (toPlane x)

/-- A square symmetry on lattice points. -/
def symMap (g : Bool × Bool × Bool) (x : Lattice) : Lattice := toLattice (sqMap g (toPlane x))

/-- A square symmetry on bonds. -/
def symEdge (g : Bool × Bool × Bool) (e : EdgeOf Lattice) : EdgeOf Lattice :=
  let f := sqBond g (toPlane e.1, e.2)
  (toLattice f.1, f.2)

/-- The conditions on the bulk families (L1079, L1090-L1093) with the symmetries `sym`. -/
structure BulkPart.IsRegular (D : BulkPart 𝕜 n) (sym : Finset (Bool × Bool × Bool)) (r M : ℕ)
    (u s δ κ : ℝ) : Prop where
  /-- bounds of the smooth errors -/
  smooth : D.smooth.IsRegular Periods.plane r M u s δ
  /-- bounds of the weights -/
  cover : D.cover.IsRegular Periods.plane M u s κ
  /-- translations -/
  translate : ∀ (a o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) q,
    D.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.smooth o P X
        (fun x => q (x + a)) ∧
      D.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.cover P X
          (fun x => q (x + a))
  /-- square symmetries -/
  square : ∀ g ∈ sym, ∀ (o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) q,
    D.smooth (symMap g o) (P.image (symMap g)) (X.image (symEdge g)) q = D.smooth o P X
        (fun x => q (symMap g x)) ∧
      D.cover (P.image (symMap g)) (X.image (symEdge g)) q = D.cover P X (fun x => q (symMap g x))
  /-- zero value and zero affine coefficient at alignment -/
  affine : ∀ (o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) (e v : Amb n)
      (h : IsFrame e v),
    D.smooth o P X (fun _ => tilt h 0) = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => D.smooth o P X fun x => tilt h (t * (x 0 - o 0 : ℤ))) 0 = 0

open Classical in
/-- Torus families agree with the bulk (L1049, L1055): the term of a small support and of a graph
inside it is the bulk term, evaluated on the periodic extension. Terms of other supports are the
period discrepancies; they are free. -/
def BulkPart.Agrees (D : BulkPart 𝕜 n) (T : Periods G) (w : ℝ) (F : TermFamily 𝕜 n G)
    (K : WeightFamily 𝕜 n G) : Prop :=
  ∀ (P : Finset Lattice) (X : Finset (EdgeOf Lattice)), IsSmallSet w P → Periods.plane.sites X ⊆ P →
      ∀ q : Config G n,
    (∀ o ∈ P, F (T.proj o) (P.image T.proj) (X.image T.projEdge) q = D.smooth o P X fun x => q
        (T.proj x)) ∧
      K (P.image T.proj) (X.image T.projEdge) q = D.cover P X fun x => q (T.proj x)

/-! ### The density -/

open Classical in
/-- The mask `a_e` (L1036): one if `r_f ≤ u e^{dist(e,f)/R}` for all bonds `f` of the periodic
extension, and zero otherwise. -/
noncomputable def Periods.mask (T : Periods G) (R u : ℝ) (q : Config G n) (e : EdgeOf G) : ℝ :=
  if ∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤ u * Real.exp (bondDist (T.liftBond e) f / R)
      then 1 else 0

section Density

variable [Fintype G] (T : Periods G)

/-- The energy `E_{i,u}` (L1033-L1038). -/
noncomputable def Periods.energy (S : StepGeometry) (i : ℕ) (u : ℝ) (q : Config G n) : ℝ :=
  ∑ e : EdgeOf G, (surrogate S.c₀ S.dStar u ‖T.diff q e‖ +
    T.mask S.rStar u q e * (‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2))

open Classical in
/-- `∑_P 1_{X_P} P` (L1088). -/
noncomputable def Periods.polySum (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (b u : ℝ)
    (q : Config G n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : G, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    a p.1 p.2 r * if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q) then
      polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0

/-- `Γ` is a signed cover of `D`: disjoint supports whose assigned sets have union `D` (L1088). -/
def IsSignedCover (D : Finset (EdgeOf G)) (Γ : Finset (Finset G × Finset (EdgeOf G))) : Prop :=
  (Γ : Set (Finset G × Finset (EdgeOf G))).PairwiseDisjoint Prod.fst ∧ (∀ α ∈ Γ, α.2.Nonempty) ∧
    ∀ e, e ∈ D ↔ ∃ α ∈ Γ, e ∈ α.2

open Classical in
/-- `Ξ` (L1086). -/
noncomputable def Periods.coverSum (K : WeightFamily 𝕜 n G) (u : ℝ) (q : Config G n) : 𝕜 :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset G × Finset (EdgeOf G)))).filter
    (IsSignedCover (Finset.univ.filter fun e => u < ‖T.diff q e‖)), ∏ α ∈ Γ, K α.1 α.2 q

open Classical in
/-- The right side of L1085-L1086. -/
noncomputable def Periods.densityForm (S : StepGeometry) (i : ℕ) (sym : Finset (Bool × Bool × Bool))
    (b u : ℝ)
    (a : PolyCoef) (vol : 𝕜) (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) (q : Config G n) : 𝕜 :=
  ((Real.exp (-b * T.energy S i u q - T.polySum sym a b u q) : ℝ) : 𝕜) *
    NormedSpace.exp (vol * Fintype.card G - ∑ o, ∑ P, ∑ X, if T.Short u X q then F o P X q else 0) *
        T.coverSum K u q

/-- The conditions under which all sums in `Periods.densityForm` converge absolutely: positive
strength, threshold and mask radius, a nonempty set of symmetries, the bound E1 of the polynomials
(L1063-L1072) and summable rows of `𝖤_i` (L946). In Theorem B they follow from
`StepGeometry.IsValid` and `CoefBound`. -/
structure DensityGuard (S : StepGeometry) (i : ℕ) (sym : Finset (Bool × Bool × Bool)) (b u : ℝ)
    (a : PolyCoef) : Prop where
  /-- the strength is positive -/
  strength : 0 < b
  /-- the threshold is positive -/
  threshold : 0 < u
  /-- the radius of the masks is positive -/
  radius : 0 < S.rStar
  /-- the average over the symmetries has a meaning -/
  symmetry : sym.Nonempty
  /-- the polynomials have finite norms at positive rates -/
  coef : ∃ σ C, CoefBound a σ C
  /-- the rows of the edge kernel are summable -/
  rows : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 μ p.2|

/-- **A regular density on a torus** (d.obs.density) at level `i` and strength `b`, with the bulk
part `D`, for periods of length at least `w`. The identity holds at every configuration; its
sums converge by `DensityGuard`. -/
def Periods.IsRegularDensity (S : StepGeometry) (i : ℕ) (sym : Finset (Bool × Bool × Bool)) (b : ℝ)
    (a : PolyCoef)
    (D : BulkPart 𝕜 n) (r M : ℕ) (u s δ κ w : ℝ) (f : Config G n → 𝕜) : Prop :=
  ∃ (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G), F.IsRegular T r M u s δ ∧
      K.IsRegular T M u s κ ∧
    D.Agrees T w F K ∧ DensityGuard S i sym b u a ∧
      ∀ q, f q = T.densityForm S i sym b u a D.vol F K q

end Density

end SigmaModel
