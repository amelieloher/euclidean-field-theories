module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SigmaModel.Defs.Forms
public import SigmaModel.Defs.Observations
public import SigmaModel.Defs.Plane
public import SigmaModel.Defs.Scales

/-!
# Regular densities and available prefixes (paper, L339, L1016–L1094)

**The one definition to change is `IsRegularPrefix`**, the predicate "the densities through level `j` have
the form and bounds of Definition 4.6, compatibly across the periods of a prefix". Theorem B (i) uses
nothing else from this file except the data over which it quantifies.

All local formulas are written on the plane `Site 0 0` and evaluated on the periodic extension of the
spins. This is the folding of L1048, and distances and lifted paths need no convention on the torus.

Two points differ from the printed definition.
* **The polynomials are a parameter**. L1082–L1094 print no bound for the
  polynomials `P_{j,m}`, but L1306 uses one, and l.step.restore needs the families of p.step.poly themselves.
  So the coefficient families are an argument of `IsRegularPrefix`. `CoefBound` bounds their five weighted
  norms by `C_L`; it is a norm of the family, since the coefficients of a polynomial are not unique.
* **Objects in place of assignments** (E2). The paper assigns loads and matches lists of terms on different
  tori. Here the terms with the same anchor, support and graph are added, the load is a function of the
  support, and a torus term with a small support (in a ball of radius `w/4`) *equals* the bulk term with the
  lifted support. Supports are connected by lattice bonds and contain the anchor:
  matching fails without connectedness, and with it every step of the induction goes through by hand.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix

namespace SigmaModel

variable {n l : ℕ}

/-! ### Bonds, paths, square symmetries -/

/-- A bond: base point and direction. -/
abbrev Bond (l : ℕ) : Type := Site l l × Fin 2

/-- The other end of a bond. -/
def Bond.tip (e : Bond l) : Site l l := e.1 + step l l e.2

/-- The difference `∇_e q` along a bond. -/
def bondDiff (q : Config (Site l l) n) (e : Bond l) : Amb n := (q e.tip : Amb n) - q e.1

/-- The set of bonds is short: `X ∩ D_u = ∅` (L1039). -/
def IsShort (u : ℝ) (X : Finset (Bond l)) (q : Config (Site l l) n) : Prop := ∀ e ∈ X, ‖bondDiff q e‖ ≤ u

/-- The sites of a graph. -/
def bondSites (X : Finset (Bond l)) : Finset (Site l l) := X.image Prod.fst ∪ X.image Bond.tip

/-- The periodic extension of a configuration to the plane. -/
def unfold (q : Config (Site l l) n) : Config (Site 0 0) n := fun x => q (toTorus l x)

/-- The centred lift of a site to the plane. -/
def liftSite (x : Site l l) : Site 0 0 := ((x.1.valMinAbs : ZMod 0), (x.2.valMinAbs : ZMod 0))

/-- The square symmetry with code `g`: exchange of the axes, then two reflections. -/
def sqMap (g : Bool × Bool × Bool) (r : Site 0 0) : Site 0 0 :=
  let s := if g.1 then (r.2, r.1) else r
  (if g.2.1 then -s.1 else s.1, if g.2.2 then -s.2 else s.2)

/-- The image of a bond of the plane under a square symmetry, again based at its lower or left end. -/
def sqBond (g : Bool × Bool × Bool) (e : Bond 0) : Bond 0 :=
  let i : Fin 2 := if g.1 then 1 - e.2 else e.2
  (if (if i = 0 then g.2.1 else g.2.2) then sqMap g e.tip else sqMap g e.1, i)

/-- The bonds of both coordinate paths from `o` to `o + r` (L1072). -/
def pathBonds (o r : Site 0 0) : Finset (Bond 0) :=
  let a := coordInt r.1
  let b := coordInt r.2
  ((Finset.Ico (min 0 a) (max 0 a) ×ˢ {0, b}).image fun s => (o + ((s.1 : ZMod 0), (s.2 : ZMod 0)), 0)) ∪
    (({0, a} ×ˢ Finset.Ico (min 0 b) (max 0 b)).image fun s => (o + ((s.1 : ZMod 0), (s.2 : ZMod 0)), 1))

/-- Scalar product of two displacements. -/
def dispInner (r s : Site 0 0) : ℝ := coordInt r.1 * coordInt s.1 + coordInt r.2 * coordInt s.2

/-! ### The free kernels and the masked energy -/

/-- The average `Q` as a matrix. -/
noncomputable def obsMatrix (φ : ℝ → ℝ) (L M : ℕ) : Matrix (Site M M) (Site (L * M) (L * M)) ℝ :=
  fun Y x => ∑ k, if x = blockSite Y k then obsWeight φ L k else 0

/-- The matrix of the forward differences. -/
def diffMatrix (l : ℕ) : Matrix (Bond l) (Site l l) ℝ :=
  fun e x => (if x = e.tip then 1 else 0) - if x = e.1 then 1 else 0

/-- `K ↦ 1 - Q (K + Q*Q)⁻¹ Q*`, one step of (e.obs.free), L781. -/
noncomputable def freeStep (φ : ℝ → ℝ) (L M : ℕ) [NeZero L] [NeZero M]
    (K : Matrix (Site (L * M) (L * M)) (Site (L * M) (L * M)) ℝ) : Matrix (Site M M) (Site M M) ℝ :=
  1 - obsMatrix φ L M * (K + (obsMatrix φ L M)ᵀ * obsMatrix φ L M)⁻¹ * (obsMatrix φ L M)ᵀ

/-- `i` steps of (e.obs.free). -/
noncomputable def freeIter (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] : (i : ℕ) →
    Matrix (Site (obsSide L w i) (obsSide L w i)) (Site (obsSide L w i) (obsSide L w i)) ℝ →
      Matrix (Site w w) (Site w w) ℝ
  | 0, K => K
  | i + 1, K => freeIter φ L w i (freeStep φ L (obsSide L w i) K)

/-- The free kernel `K_i` on the torus of side `w` (L781). -/
noncomputable def freeKernel (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ) :
    Matrix (Site w w) (Site w w) ℝ :=
  freeIter φ L w i ((diffMatrix (obsSide L w i))ᵀ * diffMatrix (obsSide L w i))

/-- The constants of the energy (L1032) and the edge kernels `𝖤_i` of l.obs.isometry (L932–L936), as
translation invariant kernels on the bonds of the plane. -/
structure StepGeometry where
  /-- `c_0` -/
  c₀ : ℝ
  /-- `d_*` -/
  dStar : ℝ
  /-- `R_*` -/
  rStar : ℝ
  /-- `𝖤_i((x,μ),(x+y,ν)) = edge i y μ ν` -/
  edge : ℕ → Site 0 0 → Fin 2 → Fin 2 → ℝ

/-- `(𝖤_i g)_e` for a field `g` on the bonds of the plane. -/
noncomputable def StepGeometry.apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : StepGeometry)
    (i : ℕ) (g : Bond 0 → V) (e : Bond 0) : V :=
  ∑' y : Site 0 0, ∑ ν, G.edge i y e.2 ν • g (e.1 + y, ν)

/-- The sign of a square symmetry on an oriented bond: `-1` if the image of the bond has the opposite direction. -/
def sqSign (g : Bool × Bool × Bool) (e : Bond 0) : ℝ := if (sqBond g e).1 = sqMap g e.1 then 1 else -1

/-- The conditions of L932–L946 and L1032: `0 < d_* < c_0/16`, `‖𝖤_i‖_{2/R_*} ≤ C`, `𝖤_i` is the positive
self-adjoint square root in `K_i = ∇*(c_0 + 𝖤_i²)∇` on every torus, it respects the square symmetries on oriented
bonds, and `𝖤_0 = √(1 - c_0) I` (L1096). -/
structure StepGeometry.IsValid (G : StepGeometry) (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (C : ℝ) : Prop where
  /-- positivity of the constants -/
  pos : 0 < G.dStar ∧ G.dStar < G.c₀ / 16 ∧ 0 < G.rStar
  /-- symmetry -/
  symm : ∀ i y μ ν, G.edge i (-y) ν μ = G.edge i y μ ν
  /-- weighted rows -/
  bound : ∀ (i : ℕ) (μ : Fin 2) (S : Finset (Site 0 0)),
    ∑ y ∈ S, ∑ ν, |G.edge i y μ ν| * Real.exp (2 / G.rStar * siteDist y 0) ≤ C
  /-- the square root of the free kernel -/
  root : ∀ (i w : ℕ) [NeZero w], 3 ≤ w → ∀ f : Site w w → ℝ,
    ∑ e : Bond w, (G.c₀ * (f e.tip - f e.1) ^ 2 +
      G.apply i (fun e' : Bond 0 => f (toTorus w e'.tip) - f (toTorus w e'.1)) (liftSite e.1, e.2) ^ 2) =
      f ⬝ᵥ (freeKernel φ L w i *ᵥ f)
  /-- positivity -/
  nonneg : ∀ (i w : ℕ) [NeZero w], 3 ≤ w → ∀ f : Bond w → ℝ,
    0 ≤ ∑ e : Bond w, f e * G.apply i (fun e' : Bond 0 => f (toTorus w e'.1, e'.2)) (liftSite e.1, e.2)
  /-- square symmetries on oriented bonds -/
  square : ∀ i g (e f : Bond 0), G.edge i ((sqBond g f).1 - (sqBond g e).1) (sqBond g e).2 (sqBond g f).2 =
    sqSign g e * sqSign g f * G.edge i (f.1 - e.1) e.2 f.2
  /-- the first kernel -/
  base : ∀ y μ ν, G.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - G.c₀) else 0

/-- The distance of the midpoints of two bonds of the plane (L1032). -/
noncomputable def bondDist (e f : Bond 0) : ℝ :=
  |((coordInt e.1.1 - coordInt f.1.1 : ℤ) : ℝ) + ((if e.2 = 0 then 1 else 0) - if f.2 = 0 then 1 else 0) / 2| +
    |((coordInt e.1.2 - coordInt f.1.2 : ℤ) : ℝ) + ((if e.2 = 1 then 1 else 0) - if f.2 = 1 then 1 else 0) / 2|

/-- `S_u` (L1034). -/
noncomputable def surrogate (c₀ d u r : ℝ) : ℝ := if r ≤ u then c₀ * r ^ 2 / 2 else d * u * r

open Classical in
/-- The energy `E_{i,u}` on the torus of side `w` (L1033–L1038), with the masks `a_e`. -/
noncomputable def maskedEnergy (G : StepGeometry) (i : ℕ) (u : ℝ) {w : ℕ} [NeZero w] (q : Config (Site w w) n) :
    ℝ :=
  ∑ e : Bond w, (surrogate G.c₀ G.dStar u ‖bondDiff q e‖ +
    if ∀ f : Bond 0, ‖bondDiff (unfold q) f‖ ≤ u * Real.exp (bondDist (liftSite e.1, e.2) f / G.rStar) then
      ‖G.apply i (bondDiff (unfold q)) (liftSite e.1, e.2)‖ ^ 2 / 2 else 0)

/-! ### The polynomials -/

/-- Coefficients of the polynomials `P_{j,2h}` of one level: a coefficient for each list of `h` pairs of
displacements (L1063–L1072). -/
abbrev PolyCoef : Type := (j h : ℕ) → (Fin h → Site 0 0 × Site 0 0) → ℝ

/-- The five pairs `(j, m/2)` of L1065. -/
def polyOrders : Finset (ℕ × ℕ) := {(1, 2), (1, 1), (2, 3), (2, 2), (2, 1)}

/-- The weight `w_σ(r) = (1+|r|)³ e^{σ|r|}` (L1065). -/
noncomputable def polyWeight (σ : ℝ) (r : Site 0 0) : ℝ := (1 + √(sqNorm r)) ^ 3 * Real.exp (σ * √(sqNorm r))

/-- **Addition to the printed definition** (E1): the five weighted norms are at most `C`, at positive rates
`σ`. In degree two the extra weight is that of L1072. -/
def CoefBound (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ p ∈ polyOrders, 0 < σ p.1 p.2 ∧ ∀ S : Finset (Fin p.2 → Site 0 0 × Site 0 0),
    ∑ r ∈ S, |a p.1 p.2 r| * (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2 +
      if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0) ≤ C

/-- `y_o(x) = Π_{q_o} q_x` (L1063). -/
noncomputable def tangAt (q : Config (Site 0 0) n) (o x : Site 0 0) : Amb n := tang (q o : Amb n) (q x : Amb n)

/-- `S_o = ¼ ∑_{|v|=1} |y_o(o+v)|²` (L1070). -/
noncomputable def unitSquare (q : Config (Site 0 0) n) (o : Site 0 0) : ℝ :=
  (∑ i, (‖tangAt q o (o + step 0 0 i)‖ ^ 2 + ‖tangAt q o (o - step 0 0 i)‖ ^ 2)) / 4

/-- One polynomial term at the anchor `o`: the average over the square group of the product of the scalar
products of `y_o(x) = Π_{q_o} q_x`; in degree two the affine part is subtracted (L1063–L1071). -/
noncomputable def polyTerm {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    ℝ :=
  (∑ g : Bool × Bool × Bool, ∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))) / 8 -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) * unitSquare q o else 0

/-- The graph of the common mask of a polynomial term (L1072). -/
def polyGraph {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) : Finset (Bond 0) :=
  (Finset.univ.biUnion fun g => Finset.univ.biUnion fun i =>
      pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2)) ∪
    Finset.univ.biUnion fun i => pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i)

open Classical in
/-- `∑_P 1_{X_P} P` (L1088): the terms of `b^{m/2-j} P_{j,m}`, folded onto the torus of side `w`. -/
noncomputable def polySum (a : PolyCoef) (b u : ℝ) {w : ℕ} [NeZero w] (q : Config (Site w w) n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : Site w w, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    a p.1 p.2 r * if IsShort u (polyGraph r (liftSite o)) (unfold q) then polyTerm r (liftSite o) (unfold q) else 0

/-! ### Loads, smooth errors and covers -/

/-- `P` lies within `M` of a lattice walk of length at most `M h` (L1047). -/
def HasLoad (M : ℕ) (P : Finset (Site l l)) (h : ℕ) : Prop :=
  ∃ c : ℕ → Site l l, (∀ i, siteDist (c i) (c (i + 1)) ≤ 1) ∧ ∀ x ∈ P, ∃ i ≤ M * h, siteDist x (c i) ≤ M

/-- The least load `h ≥ 1` which the support allows. The paper assigns a load to each term, which is at least this
one (L1047); here it is chosen as a function of the support. -/
noncomputable def load (M : ℕ) (P : Finset (Site l l)) : ℕ := sInf {h | 1 ≤ h ∧ HasLoad M P h}

/-- A set of sites of the plane is small for the period `w`: it lies in a Euclidean ball of radius `w/4`. -/
def IsSmall (w : ℕ) (P : Finset (Site 0 0)) : Prop :=
  ∃ c : Site 0 0, ∀ x ∈ P,
    16 * ((coordInt x.1 - coordInt c.1) ^ 2 + (coordInt x.2 - coordInt c.2) ^ 2) ≤ (w : ℤ) ^ 2

/-- `P` is connected by lattice bonds inside `P`. -/
def IsConnectedSupport (P : Finset (Site l l)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => b ∈ P ∧ siteDist a b ≤ 1) x y

/-- Smooth errors: a function for each anchor, support and graph. -/
abbrev SmoothFamily (n l : ℕ) : Type :=
  Site l l → Finset (Site l l) → Finset (Bond l) → Config (Site l l) n → ℝ

/-- Signed weights: a function for each support and each set of assigned bonds. -/
abbrev CoverFamily (n l : ℕ) : Type := Finset (Site l l) → Finset (Bond l) → Config (Site l l) n → ℝ

/-- The skew matrices `𝔰𝔬(n)`. -/
abbrev Skew (n : ℕ) : Type := skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- The rotation `exp A` applied to a spin. -/
noncomputable def skewRot (A : Skew n) (v : Sph n) : Sph n :=
  ⟨Matrix.toEuclideanLin (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ)) v, by
    have h : (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ))ᵀ * NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = -(A : Matrix (Fin n) (Fin n) ℝ) := by
        have := skewAdjoint.mem_iff.mp A.2
        rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [← Matrix.exp_transpose, hA, Matrix.exp_neg]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
    have h2 : ‖Matrix.toEuclideanLin (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ)) (v : Amb n)‖ ^ 2 =
        ‖(v : Amb n)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have h3 : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = x ⬝ᵥ x := fun x => by simp [dotProduct, sq]
      rw [h3, h3]
      change (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (v : Amb n).ofLp) ⬝ᵥ
        (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (v : Amb n).ofLp) = _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
    have h4 : ‖(v : Amb n)‖ = 1 := by simp
    rw [h4] at h2
    simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by simpa using h2)⟩

/-- The configuration `q_x ↦ exp(∑_j z_j A_{j,x}) q_x` of L1076. -/
noncomputable def rotateBy {m : ℕ} (A : Fin m → Site l l → Skew n) (z : Fin m → ℝ) (q : Config (Site l l) n) :
    Config (Site l l) n := fun x => skewRot (∑ j, z j • A j x) (q x)

/-- `[f] ≤ N` for the norm of L1074–L1078 at the anchor `o`: the suprema of the mixed derivatives through
order eight, over spins with chords below `4u` on `X`, have sum at most `N`. -/
def SmoothNormLe (u : ℝ) (o : Site l l) (X : Finset (Bond l)) (f : Config (Site l l) n → ℝ) (N : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∑ m ∈ Finset.range 9, a m ≤ N ∧ ∀ m < 9, ∀ q, (∀ e ∈ X, ‖bondDiff q e‖ < 4 * u) →
    ∀ A : Fin m → Site l l → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (siteDist x o : ℝ)) ^ 8 * ‖v‖) →
      |iteratedFDeriv ℝ m (fun z => f (rotateBy A z q)) 0 fun j => Pi.single j 1| ≤ a m

/-- The bounds of a family of smooth errors at the exponent `s` (L1074, L1079, L1090). -/
structure SmoothFamily.IsRegular (F : SmoothFamily n l) (M : ℕ) (u s δ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- the anchor lies in the graph, the graph in the support, and the support is connected -/
  supp : ∀ o P X, F o P X ≠ 0 → o ∈ bondSites X ∧ bondSites X ⊆ P ∧ IsConnectedSupport P
  /-- `f_X` uses only `X` -/
  isLocal : ∀ o P X, DependsOn (F o P X) (bondSites X : Set (Site l l))
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ o P X (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F o P X (rotConfig g q) = F o P X q
  /-- eight derivatives along every finite family of rotations, over spins with chords below `4u` on `X` -/
  smooth : ∀ o P X q, (∀ e ∈ X, ‖bondDiff q e‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → Site l l → Skew n),
    ContDiffAt ℝ 8 (fun z : Fin m → ℝ => F o P X (rotateBy A z q)) 0
  /-- the weighted sum over the terms at one anchor -/
  bound : ∃ N : Site l l → Finset (Site l l) → Finset (Bond l) → ℝ,
    (∀ o P X, SmoothNormLe u o X (F o P X) (N o P X)) ∧
      ∀ o (S : Finset (Finset (Site l l) × Finset (Bond l))),
        ∑ p ∈ S, Real.exp (s * load M p.1) * N o p.1 p.2 ≤ δ

/-- The conditions on the signed weights at the exponent `s` (L1088, L1091, L2147). -/
structure CoverFamily.IsRegular (K : CoverFamily n l) (M : ℕ) (u s κ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- measurability -/
  measurable : ∀ P J, Measurable (K P J)
  /-- `k_α` uses only the spins of its support -/
  isLocal : ∀ P J, DependsOn (K P J) (P : Set (Site l l))
  /-- where the weight is not zero, `J_α` is nonempty, lies in the support, consists of long bonds, and the
  support is connected -/
  active : ∀ P J q, K P J q ≠ 0 →
    J.Nonempty ∧ bondSites J ⊆ P ∧ IsConnectedSupport P ∧ ∀ e ∈ J, u < ‖bondDiff q e‖
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ P J (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, K P J (rotConfig g q) = K P J q
  /-- the weighted sum over the supports which contain one site -/
  bound : ∃ N : Finset (Site l l) → Finset (Bond l) → ℝ, (∀ P J q, |K P J q| ≤ N P J) ∧
    ∀ x (S : Finset (Finset (Site l l) × Finset (Bond l))), (∀ p ∈ S, x ∈ p.1) →
      ∑ p ∈ S, Real.exp (s * load M p.1) * N p.1 p.2 ≤ κ

/-- The part of the density which is common to all periods, besides the polynomials: the volume scalar and
the families on the plane. -/
structure BulkData (n : ℕ) where
  /-- `v_i^vol` -/
  vol : ℝ
  /-- the smooth errors on the plane -/
  smooth : SmoothFamily n 0
  /-- the signed weights on the plane -/
  cover : CoverFamily n 0

/-- The conditions on the bulk families (L1079, L1090–L1093). -/
structure BulkData.IsRegular (D : BulkData n) (M : ℕ) (u s δ κ : ℝ) : Prop where
  /-- bounds of the smooth errors -/
  smooth : D.smooth.IsRegular M u s δ
  /-- bounds of the weights -/
  cover : D.cover.IsRegular M u s κ
  /-- translations -/
  translate : ∀ (a o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
    D.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.smooth o P X (fun x => q (x + a)) ∧
      D.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.cover P X (fun x => q (x + a))
  /-- square symmetries -/
  square : ∀ g (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
    D.smooth (sqMap g o) (P.image (sqMap g)) (X.image (sqBond g)) q = D.smooth o P X (fun x => q (sqMap g x)) ∧
      D.cover (P.image (sqMap g)) (X.image (sqBond g)) q = D.cover P X (fun x => q (sqMap g x))
  /-- zero value and zero affine coefficient at alignment -/
  affine : ∀ (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) (e v : Amb n) (h : IsFrame e v),
    D.smooth o P X (fun _ => tilt h 0) = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => D.smooth o P X fun x => tilt h (t * (coordInt x.1 - coordInt o.1 : ℤ))) 0 = 0

/-- Torus families agree with the bulk (L1049, L1055, L1995): the term of a small support and of a graph inside
it is the bulk term with the lifted support, evaluated on the periodic extension. All other torus terms are free.
The graph must lie in the support: a graph moved by one period has the same image on the torus and no bulk term. -/
def AgreesWithBulk (D : BulkData n) {w : ℕ} (F : SmoothFamily n w) (K : CoverFamily n w) : Prop :=
  ∀ (P : Finset (Site 0 0)) (X : Finset (Bond 0)), IsSmall w P → bondSites X ⊆ P → ∀ q,
    (∀ o ∈ P, F (toTorus w o) (P.image (toTorus w)) (X.image fun e => (toTorus w e.1, e.2)) q =
      D.smooth o P X (unfold q)) ∧
    K (P.image (toTorus w)) (X.image fun e => (toTorus w e.1, e.2)) q = D.cover P X (unfold q)

/-- `Γ` is a signed cover of `D`: disjoint supports whose assigned sets have union `D` (L1088). -/
def IsCover (D : Finset (Bond l)) (Γ : Finset (Finset (Site l l) × Finset (Bond l))) : Prop :=
  (Γ : Set (Finset (Site l l) × Finset (Bond l))).PairwiseDisjoint Prod.fst ∧ (∀ α ∈ Γ, α.2.Nonempty) ∧
    Γ.biUnion Prod.snd = D

open Classical in
/-- `Ξ` (L1086). -/
noncomputable def coverSum {w : ℕ} [NeZero w] (K : CoverFamily n w) (u : ℝ) (q : Config (Site w w) n) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset (Site w w) × Finset (Bond w)))).filter
    (IsCover (Finset.univ.filter fun e => u < ‖bondDiff q e‖)), ∏ α ∈ Γ, K α.1 α.2 q

open Classical in
/-- The right side of L1085–L1086 on the torus of side `w`, at level `i` and strength `b`. -/
noncomputable def densityForm (G : StepGeometry) (i : ℕ) (b u : ℝ) (a : PolyCoef) (D : BulkData n) {w : ℕ}
    [NeZero w] (F : SmoothFamily n w) (K : CoverFamily n w) (q : Config (Site w w) n) : ℝ :=
  Real.exp (D.vol * (w : ℝ) ^ 2 - b * maskedEnergy G i u q - polySum a b u q -
    ∑ o, ∑ P, ∑ X, if IsShort u X q then F o P X q else 0) * coverSum K u q

/-- **The densities through level `j` on side `R` have the form and bounds of Definition 4.6, with the common
bulk data `D i`**: "the prefix of length `j` is available on side `R`" (L339, L349), jointly for all sides that
use the same `D`. The polynomials `a i` are a parameter. The other parameters are those of the grid: `N` levels,
terminal stiffness `H`, exponents `P_cut` and `D_log`; at level `i` there are `k = N - i` observations left. The
exponent of the bounds is 64 (L1089–L1092). The density at level `i` is the literal output `obsIter` of `i`
observations started from `e^{-𝒱}`, without a normalising factor. All sides
`R / L^i` are at least three (L200). -/
def IsRegularPrefix (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (G : StepGeometry) (a : ℕ → PolyCoef)
    (H P Dlog β : ℝ) (N : ℕ) (b : ℕ → ℝ) (D : ℕ → BulkData n) (j R : ℕ) : Prop :=
  j ≤ N ∧ 3 * L ^ j ≤ R ∧ L ^ j ∣ R ∧ ∀ i ≤ j, (D i).IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepDelta n L H Dlog (N - i))
      (stepW n L H P (N - i)) ∧
    ∀ (w : ℕ) [NeZero w], L ^ i * w = R → ∃ (F : SmoothFamily n w) (K : CoverFamily n w),
      F.IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepDelta n L H Dlog (N - i)) ∧
      K.IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepW n L H P (N - i)) ∧
      AgreesWithBulk (D i) F K ∧
      ∀ V, obsIter φ L w i b (fun q => Real.exp (-torusEnergy β q)) V =
        densityForm G i (b i) (stepU n L H P (N - i)) (a i) (D i) F K V

end SigmaModel
