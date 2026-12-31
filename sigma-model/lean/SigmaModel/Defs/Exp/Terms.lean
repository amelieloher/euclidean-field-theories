module

public import SigmaModel.Defs.Exp.Step

/-!
# The exponents of the optional factors (paper, L1445-L1477, L1527-L1534)

The exponents of one kind with the same origin block `o` and the same set `P` of blocks are added
before the factor `1 + χ(e^W - 1)` is formed. So the list of factors is finite on a torus, and an
index `(kind, o, P)` depends on the geometry only; the exponent `W` depends on the marks, the output
and the input spins.

* `loc`: all terms of finite range `M/5`, of order two. They are the six kinds of terms of
  (e.obs.energy) which are not assigned to marks, after the subtraction of the affine squares; the
  stationary squares; `log(J(ξ)/J(0))` (L1450). Here `P = ∅`.
* `mat 0`, `mat 1`, `mat 2`: the trace and the tangent term without a residual of a window, of
  orders two, four, and at least six (L1457-L1463, L1608-L1614).
* `res`: the walks which contain a residual `𝖴_v`, from the two series of l.obs.window, the trace
  and the tangent term (L1616-L1629). Exceptional.
* `tail`: the two kinetic tails (L1463-L1467, L1636-L1640). Exceptional.
* `poly 0`, `poly 1`: the old polynomials of orders two and four (L1467, L1642-L1646).
* `smooth`: the old smooth errors, of order four (L1467, L1648).

For the matrix kinds `P` is the set of blocks visited by a walk. The sum over the walks which visit
exactly `P` is written without walks, by inclusion and exclusion over the sets `R ⊆ P` to which all
matrices are restricted. For tails, polynomials and errors `P` is the set of blocks which meet the
paths and graphs. Displacements are taken on the plane and then folded (L1752).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- The kinds of exponents. -/
inductive TermKind : Type where
  /-- terms of finite range -/
  | loc
  /-- trace and tangent term of order `2(j+1)`; for `j = 2` all higher orders -/
  | mat (j : Fin 3)
  /-- walks with a residual of a window -/
  | res
  /-- kinetic tails -/
  | tail
  /-- old polynomials of order `2(j+1)` -/
  | poly (j : Fin 2)
  /-- old smooth errors -/
  | smooth
  deriving DecidableEq, Fintype

/-- The order of a kind (L1528-L1532); exceptional kinds have order six. -/
def TermKind.order : TermKind → ℕ
  | loc => 2
  | mat j => 2 * (j + 1)
  | res => 6
  | tail => 6
  | poly j => 2 * (j + 1)
  | smooth => 4

/-- The exceptional kinds (L1527). -/
def TermKind.IsExceptional (κ : TermKind) : Prop := κ = res ∨ κ = tail

/-! ### Trace and tangent term on a finite set of sites -/

section Matrices

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `-½ H_{xy} |T_x - T_y|²` (L1112, L1606). For `H = 𝖢⁻¹` this is `radialError`. -/
noncomputable def chordMat (H : Matrix ι ι ℝ) (T : ι → Sph n) : Matrix ι ι ℝ :=
  fun x y => -(H x y) / 2 * ‖(T x : Amb n) - T y‖ ^ 2

/-- The term with `j + 1` insertions of `N` in `½ (log(I + CN))_{xx}` (L1460, L1610). -/
noncomputable def traceTerm (C N : Matrix ι ι ℝ) (j : ℕ) (x : ι) : ℝ :=
  (-1) ^ j / (2 * (j + 1)) * ((C * N) ^ (j + 1)) x x

/-- The part starting at `x` of `-(b/2) ⟨z, R (-CN)^j C R* z⟩` with `R_{xw} = H_{xw} Π_{T_x} T_w`
(L1461, L1610), `j` insertions of `N`. -/
noncomputable def tangentTerm (b : ℝ) (H C N : Matrix ι ι ℝ) (T : ι → Sph n) (z : ι → Amb n) (j : ℕ)
    (x : ι) : ℝ :=
  -(b / 2) * ∑ y, ∑ w, ∑ w', ((-(C * N)) ^ j * C) w w' *
    inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x) *
      inner ℝ (H y w' • tang (T y : Amb n) (T w')) (z y)

end Matrices

namespace StepOn

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

/-! ### Terms of finite range -/

open Classical in
/-- `v` if the place `a` is farther than `t M` from the marks, and zero otherwise. -/
noncomputable def beyond (m : Finset (Mark G G')) (t : ℝ) (a : Lattice) (v : ℝ) : ℝ :=
  if X.Near m t a then 0 else v

/-- `½(|𝓡_h|² - |(Dξ + F^a)_h|²)`: the energy of a row after subtraction of the affine square
(L1433). -/
noncomputable def rowRest (h : RowOf G ⊕ G') : ℝ :=
  (‖X.phys s.B s.q s.V h‖ ^ 2 - ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2) / 2

/-- `½|r^a_h|²`: the stationary square of a row (L1434). -/
noncomputable def rowStat (h : RowOf G ⊕ G') : ℝ := ‖X.resid s h‖ ^ 2 / 2

/-- The terms of finite range at a bond or at a block: the rest of the energy beyond `5M` and the
stationary square beyond `8M`. -/
noncomputable def rowFar (h : RowOf G ⊕ G') : ℝ :=
  let a := rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)
  X.beyond s.m 5 a (X.rowRest s h) + X.beyond s.m 8 a (X.rowStat s h)

/-- The terms `U_f + Z_f + ∑ N` at a bond between blocks, beyond `5M`, on the quadratic branch.
There `C_f = 0`. -/
noncomputable def bondFar (f : X.T'.bondsIn s.B) : ℝ :=
  let D := X.quad s.B s.q s.V
  X.beyond s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) (D.U f + D.Z f +
    ∑ i, D.N (Sum.inl (i, f)))

/-- The term `N` at a plaquette, beyond `5M`. -/
noncomputable def plaquetteFar (Y : X.T'.plaquettesIn s.B) : ℝ :=
  X.beyond s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1)) ((X.quad s.B s.q s.V).N (Sum.inr Y))

open Classical in
/-- `W_loc(o)`: the terms of finite range with origin in the block `o` (L1433, L1450-L1456). A term
at a bond is shared equally between the blocks of its ends. The Jacobian
`log(J(ξ)/J(0)) = -log(T·q)` enters beyond `14M`. -/
noncomputable def locExp (o : G') : ℝ :=
  -X.b * (∑ e ∈ X.edges s.B, endWeight X.g X.T X.T' e o * ∑ i, X.rowFar s (Sum.inl (i, e)) +
      ∑ Y ∈ s.B.filter (· = o), X.rowFar s (Sum.inr Y) +
      ∑ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o * X.bondFar s f +
      ∑ Y : X.T'.plaquettesIn s.B, cornerWeight X.T' Y.1 o * X.plaquetteFar s Y) -
    ∑ x ∈ (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o,
      X.beyond s.m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x)))

/-! ### Walks -/

open Classical in
/-- The free sites in the blocks `R`. -/
noncomputable def freeIn (R : Finset G') : Finset G := X.free s.B s.m ∩ X.sites R

/-- `𝖢`, restricted to the blocks `R`. -/
noncomputable def walkC (R : Finset G') : Matrix (X.freeIn s R) (X.freeIn s R) ℝ :=
  fun x y => X.covK s.B s.m x y

/-- `A = D*D = A₀[E,E]`, restricted to the blocks `R`. -/
noncomputable def walkA (R : Finset G') : Matrix (X.freeIn s R) (X.freeIn s R) ℝ :=
  fun x y => X.prec x y

open Classical in
/-- `(I + 𝖴₀)⁻¹ A` with all indices in the blocks `R`; without the restriction this is `𝖧 = 𝖢⁻¹`
(L1604). -/
noncomputable def walkH (R : Finset G') : Matrix (X.freeIn s R) (X.freeIn s R) ℝ :=
  (1 + Matrix.of fun x y : X.freeIn s R =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)⁻¹ * X.walkA s R

/-- The parent spins of the free sites. -/
noncomputable def walkT (R : Finset G') (x : X.freeIn s R) : Sph n := X.parent s.V x

open Classical in
/-- The ordinary part with `j` insertions: `j + 1` in the trace, `j` in the tangent term, with `A`
in place of `𝖧` (L1608-L1614). The tangent term is the difference of its values at `ξ` and at `μ`.
-/
noncomputable def matAt (R : Finset G') (j : ℕ) (x : X.freeIn s R) : ℝ :=
  let N := chordMat (X.walkA s R) (X.walkT s R)
  let t := fun z : G → Amb n =>
    tangentTerm X.b (X.walkA s R) (X.walkC s R) N (X.walkT s R) (fun y => z y) j x
  traceTerm (X.walkC s R) N j x + (t (X.coord s.V s.q) - t (X.mu s))

open Classical in
/-- The part with at least one residual (L1604, L1616-L1620): the two series of l.obs.window with
the multiplier `d/2`, and the differences between the series with `𝖧` and with `A`. -/
noncomputable def resAt (R : Finset G') (x : X.freeIn s R) : ℝ :=
  let E := X.free s.B s.m
  let C := fun v => windowCov X.prec X.T.dist E X.range v
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  let H := X.walkH s R
  let A := X.walkA s R
  let N := chordMat H (X.walkT s R)
  let N' := chordMat A (X.walkT s R)
  let t := fun z : G → Amb n =>
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) +
      ∑' j, (tangentTerm X.b H (X.walkC s R) N (X.walkT s R) (fun y => z y) j x -
        tangentTerm X.b A (X.walkC s R) N' (X.walkT s R) (fun y => z y) j x)
  ((n : ℝ) - 1) / 2 *
      ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag (X.freeIn s R) kerOne (U 0) (j + 1) x) +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          walkDiag (X.freeIn s R) (C v) (fun x y => -U v x y) (j + 1) x) +
    ∑' j, (traceTerm (X.walkC s R) N j x - traceTerm (X.walkC s R) N' j x) +
    (t (X.coord s.V s.q) - t (X.mu s))

open Classical in
/-- The sum over the walks which start in the block `o` and visit exactly the blocks `P`: inclusion
and exclusion over `R ⊆ P` (Möbius inversion of the values `f R x` with all indices in `R`). -/
noncomputable def walkSum (f : (R : Finset G') → X.freeIn s R → ℝ) (o : G') (P : Finset G') : ℝ :=
  ∑ R ∈ P.powerset, (-1) ^ (P \ R).card *
    ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x else 0

/-- `W_{mat j}`; for `j = 2` the sum over all higher insertions (L1630-L1634). -/
noncomputable def matExp (j : Fin 3) (o : G') (P : Finset G') : ℝ :=
  X.walkSum s (fun R x => if j = 2 then ∑' l, X.matAt s R (l + 2) x else X.matAt s R j x) o P

/-- `W_res` -/
noncomputable def resExp (o : G') (P : Finset G') : ℝ := X.walkSum s (X.resAt s) o P

/-! ### Kinetic tails -/

open Classical in
/-- A displacement pair in the input kinetic tail (L1463–L1466). -/
noncomputable def tailInSummand (P : Finset G') (e : EdgeOf G)
    (f : EdgeOf Lattice × EdgeOf Lattice) : ℝ :=
  let e₀ : EdgeOf Lattice := (X.T.lift e.1, e.2)
  if blocksOf X.g X.T X.T' ((bondPathSites e₀ f.1 ∪ bondPathSites e₀ f.2).image X.T.proj) = P ∧
      ¬ (placeDist (edgePlace e₀) (edgePlace f.1) ≤ cutRange X.M ∧
        placeDist (edgePlace e₀) (edgePlace f.2) ≤ cutRange X.M) then
    X.O.root e₀ f.1 * X.O.root e₀ f.2 *
      inner ℝ (X.T.diff s.q (X.T.projEdge f.1)) (X.T.diff s.q (X.T.projEdge f.2)) else 0

open Classical in
/-- A displacement pair in the output kinetic tail (L1463–L1466). -/
noncomputable def tailOutSummand (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) : ℝ :=
  let e₀ : EdgeOf Lattice := (X.T'.lift e.1, e.2)
  if (bondPathSites e₀ f.1 ∪ bondPathSites e₀ f.2).image X.T'.proj = P ∧
      ¬ (placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.1) ≤ cutRange X.M ∧
        placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.2) ≤ cutRange X.M) then
    X.O.root' e₀ f.1 * X.O.root' e₀ f.2 *
      inner ℝ (X.T'.diff s.V (X.T'.projEdge f.1)) (X.T'.diff s.V (X.T'.projEdge f.2)) else 0

open Classical in
/-- Input tail with origin `o` and blocks `P` (L1463-L1467): the products `½ a_e 𝖤_{ef}∇_f q ·
𝖤_{ef'}∇_{f'}q` with at least one omitted displacement, for which the paths from `e` to `f` and `f'`
meet exactly the blocks `P`. -/
noncomputable def tailIn (o : G') (P : Finset G') : ℝ :=
  ∑ e ∈ X.edges s.B, endWeight X.g X.T X.T' e o * (X.T.mask X.S.rStar X.u s.q e / 2) *
    ∑' f, X.tailInSummand s P e f

open Classical in
/-- Output tail (L1463-L1467), with output masks one if there is no marked output bond. -/
noncomputable def tailOut (o : G') (P : Finset G') : ℝ :=
  ∑ e ∈ X.T'.bondsIn s.B, coarseEndWeight X.T' e o *
    ((if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) / 2) *
    ∑' f, X.tailOutSummand s P e f

/-! ### Old polynomials and old smooth errors -/

open Classical in
/-- The mask of a graph (L1467-L1468): a smooth product, one through `u/2` and zero from `u` on each
bond, if the graph is entirely beyond `14M` from the marks; otherwise the original mask. -/
noncomputable def graphMask (E : Finset (EdgeOf G)) : ℝ :=
  if ∀ e ∈ E, ¬ X.Near s.m 14 (X.T.bondPlace e) then
    ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2) (‖X.T.diff s.q e‖ ^ 2)
  else if X.T.Short X.u E s.q then 1 else 0

open Classical in
/-- The bonds of the torus in the graph of a polynomial term. -/
noncomputable def polyEdges {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) : Finset (EdgeOf G) :=
  (polyGraphOn X.sym r (toPlane (X.T.lift x))).image fun e => X.T.projEdge (toLattice e.1, e.2)

open Classical in
/-- The old polynomials of order `2j` (L1467), negative, with their masks. -/
noncomputable def polyExp (j : ℕ) (o : G') (P : Finset G') : ℝ :=
  -∑ h ∈ polyOrders.filter (·.1 = j), X.b ^ ((h.2 : ℤ) - h.1) * ∑ x ∈ X.sites {o},
    ∑' r : Fin h.2 → Site 0 0 × Site 0 0,
      if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
        X.poly h.1 h.2 r * X.graphMask s (X.polyEdges r x) *
          polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend s.q) else 0

open Classical in
/-- The old smooth errors (L1467), negative, with their masks: anchor in `o`, support meeting
exactly the blocks `P`. -/
noncomputable def smoothExp (o : G') (P : Finset G') : 𝕜 :=
  -∑ x ∈ X.sites {o}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => blocksOf X.g X.T X.T' Q = P,
    ∑ E ∈ (X.edges P).powerset, (X.graphMask s E : 𝕜) * X.F x Q E s.q

/-- **The exponent `W`** of the kind `κ` with origin `o` and blocks `P`. -/
noncomputable def expo (κ : TermKind) (o : G') (P : Finset G') : 𝕜 :=
  match κ with
  | .loc => by classical exact if P = ∅ then (X.locExp s o : 𝕜) else 0
  | .mat j => (X.matExp s j o P : 𝕜)
  | .res => (X.resExp s o P : 𝕜)
  | .tail => ((X.b * (X.tailOut s o P - X.tailIn s o P) : ℝ) : 𝕜)
  | .poly j => (X.polyExp s (j + 1) o P : 𝕜)
  | .smooth => X.smoothExp s o P

end StepOn

end SigmaModel

