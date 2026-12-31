module

public import SigmaModel.Defs.Step.FormalStep

/-!
# Returning to the masked density: the maps of families (paper, L1799-L1804, L2068-L2137)

Section 5 writes the density after one step as `T'.densityForm S (i+1) sym b u' 0 vol F₁ K₁`, with
raw families `F₁ = X.smoothOut`, `K₁ = X.coverOut`, no polynomials and the old strength `b`. Here
the polynomials and the new strength are put back. Everything is an explicit function of the raw
families, so it can be used for complex families and for their derivatives (L6963-L7036).

**Smooth errors.** Let `c_X, a_X` be the value and the affine coefficients of the raw term `X` of
the *bulk*, `A = ∑_X a_X` over one anchor. The output strength is `b' = b + A`. The energy at an
anchor `Y` is a sum of symmetrised terms `E_X` with affine coefficients `a^E_X`, `∑ a^E_X = 1`.
The family `counter` consists of `c_X + (a_X - A a^E_X) S_Y + A E_X + P'_X`, where `P'` are the
next polynomials with the prefactors of `b'`. At each key its value and affine coefficients are
those of the raw term, and its sum over an anchor is `∑ c_X + A E'_Y + P'_Y`. The new smooth
errors are `gather (raw - counter)`, where `gather` adds all terms whose support lies in the ball
`𝓑_Y` of radius `M'` and gives them the graph of the ball.

**Two directions.** A symmetry `γ` maps the key `X` to `γ X`, and the coefficient of `γ X` in the
direction `x_0` is that of `X` in the direction `γ⁻¹ x_0`. The two coefficients of one key differ,
and `a_X S_Y` with one number `a_X` would not be covariant. So `S_Y = S_Y^0 + S_Y^1` and each part
takes the coefficient of its direction. The paper has one number, since it averages each term over
its orbit.

**Orbits need the ball.** The contraction uses the average over the square about the old anchor
(L1861, L1973). The images of a support meet different blocks, so the raw keys separate them. Only
after `gather` they have one key, "for `h_X ≤ L^{1/4}` the output graph includes the ball" (L1804).

**Mask changes.** Terms change their masks, and `c_X`, `P'` and the energy have other masks than
their keys. The sum of all these changes at a support `P` is `changeOn P`. It vanishes unless `P`
contains a long bond, and it is of size `O(u')`. `joinCover` of Section 5 puts the factors
`e^{D_P} - 1` into the cover (L1743-L1748).

**Tori.** On a torus the raw families are those of the torus, and the counter terms are the folded
bulk terms. So all scalars are bulk sums, supports are never reduced, and a small support carries
the bulk term.
-/

@[expose] public section

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

/-! ### Folding, balls, regrouping -/

section Regroup

variable (T : Periods G) (M : ℕ) (u : ℝ)

/-- Terms which only change the masks: a function for each anchor and support. -/
abbrev ChangeFamily (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G : Type) : Type :=
  G → Finset G → Config G n → 𝕜

open Classical in
/-- A family of the plane folded onto a torus: at one key the sum over all lifts (L1048). -/
noncomputable def Periods.foldTerms (F : TermFamily 𝕜 n Lattice) : TermFamily 𝕜 n G :=
  fun Y P X V =>
  ∑' p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
      p.1.image T.proj = P ∧ p.2.image T.projEdge = X},
    F (T.lift Y) p.1.1 p.1.2 fun x => V (T.proj x)

open Classical in
/-- The same for mask changes. -/
noncomputable def Periods.foldChanges (D : ChangeFamily 𝕜 n Lattice) : ChangeFamily 𝕜 n G :=
  fun Y P V =>
  ∑' Q : {Q : Finset Lattice // Q.image T.proj = P}, D (T.lift Y) Q fun x => V (T.proj x)

open Classical in
/-- The ball `𝓑_Y` of radius `M`. -/
noncomputable def Periods.ball (Y : G) : Finset G := (planeBall (T.lift Y) M).image T.proj

open Classical in
/-- **Regrouping** (L1804): all terms at `Y` with support in the ball `𝓑_Y` are added and get the
support and the graph of the ball; the others are not changed. -/
noncomputable def TermFamily.gather (F : TermFamily 𝕜 n G) : TermFamily 𝕜 n G := fun Y P X V =>
  if P ⊆ T.ball M Y ∧ X ⊆ T.bondsIn (T.ball M Y) then
    if P = T.ball M Y ∧ X = T.bondsIn (T.ball M Y) then
      ∑ Q ∈ (T.ball M Y).powerset, ∑ Z ∈ (T.bondsIn (T.ball M Y)).powerset, F Y Q Z V else 0
  else F Y P X V

open Classical in
/-- The terms with support outside the ball: they are not changed by `gather`. -/
noncomputable def TermFamily.away (F : TermFamily 𝕜 n G) : TermFamily 𝕜 n G := fun Y P X V =>
  if P ⊆ T.ball M Y ∧ X ⊆ T.bondsIn (T.ball M Y) then 0 else F Y P X V

open Classical in
/-- `1{X ∩ D_u = ∅}` -/
noncomputable def Periods.short (X : Finset (EdgeOf G)) (V : Config G n) : 𝕜 :=
  if T.Short u X V then 1 else 0

open Classical in
/-- The change of the masks in `gather`. -/
noncomputable def TermFamily.gatherChange (F : TermFamily 𝕜 n G) : ChangeFamily 𝕜 n G :=
  fun Y P V =>
  if P = T.ball M Y then
    ∑ Q ∈ (T.ball M Y).powerset, ∑ Z ∈ (T.bondsIn (T.ball M Y)).powerset,
      (T.short u (T.bondsIn (T.ball M Y)) V - T.short u Z V) * F Y Q Z V
  else 0

end Regroup

/-! ### The data of a restoration -/

/-- The part of `S_Y` in the direction `μ` (L1070): `S_Y = ∑_μ S_Y^μ`. Along an affine field in the
direction `ν` its coefficient is one for `μ = ν` and zero otherwise. -/
noncomputable def axisSquare (μ : Fin 2) (Y : Lattice) (V : Config Lattice n) : ℝ :=
  let q := Periods.plane.extend V
  let o := toPlane Y
  (‖tangAt q o (o + step 0 0 μ)‖ ^ 2 + ‖tangAt q o (o - step 0 0 μ)‖ ^ 2) / 4

/-- What the restoration at one level uses, for all periods: geometry, level, symmetries and
polynomials of the *output*, the old strength, the output scales `M', u'`, and the raw smooth
errors of the bulk. The frame serves the affine test; the results do not depend on it, since the
families are invariant under rotations. -/
structure Restoration (𝕜 : Type) [RCLike 𝕜] (n : ℕ) where
  /-- `c₀, d_*, R_*` and the edge kernels -/
  geom : StepGeometry
  /-- the output level -/
  lvl : ℕ
  /-- the square symmetries -/
  sym : Finset (Bool × Bool × Bool)
  /-- the next polynomials -/
  poly : PolyCoef
  /-- the strength before the restoration -/
  b : ℝ
  /-- the output scale `M'` -/
  M : ℕ
  /-- the output threshold `u'` -/
  u : ℝ
  /-- the raw smooth errors of the bulk -/
  raw : TermFamily 𝕜 n Lattice
  /-- the pole of the affine test -/
  e : Amb n
  /-- its direction -/
  v : Amb n
  /-- they are orthonormal -/
  frame : IsFrame e v

namespace Restoration

variable (R : Restoration 𝕜 n)

/-! #### Affine tests -/

/-- The aligned value. -/
noncomputable def testValue (f : Config Lattice n → 𝕜) : 𝕜 := f fun _ => tilt R.frame 0

/-- The affine coefficient at the anchor `Y` in the direction `μ`; the class tests `μ = 0`
(`BulkPart.IsRegular`). -/
noncomputable def testSlope (μ : Fin 2) (Y : Lattice) (f : Config Lattice n → 𝕜) : 𝕜 :=
  iteratedDeriv 2 (fun t : ℝ => f fun x => tilt R.frame (t * (x μ - Y μ : ℤ))) 0

/-- The aligned and affine tests are absolutely summable at every bulk anchor (L2118). -/
def RawTestsSummable : Prop :=
  ∀ Y : Lattice,
    (Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testValue (R.raw Y p.1 p.2)‖) ∧
    ∀ μ : Fin 2, Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testSlope μ Y (R.raw Y p.1 p.2)‖

/-- `Δ`: the sum of the affine coefficients of the raw terms at one anchor (L2119). It contains
`α + ζ/b`. -/
noncomputable def shift : 𝕜 :=
  ∑' p : Finset Lattice × Finset (EdgeOf Lattice), R.testSlope 0 0 (R.raw 0 p.1 p.2)

/-- **The output strength** `b' = b + ∑_X a_X` (L1998). -/
noncomputable def strength : 𝕜 := (R.b : 𝕜) + R.shift

/-- The sum of the aligned values at one anchor, which goes into the volume scalar (L2168). -/
noncomputable def scalar : 𝕜 :=
  ∑' p : Finset Lattice × Finset (EdgeOf Lattice), R.testValue (R.raw 0 p.1 p.2)

/-! #### The energy as a sum over origins -/

open Classical in
/-- The bonds of the plane in the graph of a list of displacements. It contains the four unit bonds
at `Y`. -/
noncomputable def graph (Y : Lattice) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Finset (EdgeOf Lattice) :=
  (polyGraphOn R.sym r (toPlane Y)).image fun e => (toLattice e.1, e.2)

/-- The four unit bonds at `Y`. -/
noncomputable def star (Y : Lattice) : Finset (EdgeOf Lattice) := R.graph Y (h := 0) Fin.elim0

/-- The graph `G_λ` of the bonds `f, h` seen from `Y`: paths to their ends, the images under the
symmetries, and the unit bonds (L2071). -/
noncomputable def squareGraph (Y : Lattice) (f h : EdgeOf Lattice) : Finset (EdgeOf Lattice) :=
  R.graph Y ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
    (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]

/-- The part of the energy at `e` with the bonds `f, h` in the square of `𝖤∇V` and the origin `Y`.
-/
noncomputable def rootPart (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) : ℝ :=
  coarseEndWeight Periods.plane e Y / 2 * (R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2) *
    inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h)

open Classical in
/-- The same with the term `c₀ |∇_e V|²/2` at `f = h = e`. -/
noncomputable def squarePart (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) : ℝ :=
  (if f = e ∧ h = e then coarseEndWeight Periods.plane e Y / 2 * R.geom.c₀ *
    ‖Periods.plane.diff V e‖ ^ 2 else 0) + R.rootPart Y e f h V

/-- The configuration `V` seen after the symmetry `γ` about `Y`. -/
def turned (γ : Bool × Bool × Bool) (Y : Lattice) (V : Config Lattice n) : Config Lattice n :=
  fun x => V (Y + symMap γ (x - Y))

/-- `E_λ`: the average over the symmetries about `Y` (L2069). -/
noncomputable def squareAvg (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) : ℝ :=
  (∑ γ ∈ R.sym, R.squarePart Y e f h (turned γ Y V)) / R.sym.card

open Classical in
/-- The energy at the origin `Y` by support and graph (L2068-L2073). -/
noncomputable def energyRaw : TermFamily 𝕜 n Lattice := fun Y P X V =>
  ((∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
    if Periods.plane.sites X = P ∧ R.squareGraph Y l.2.1 l.2.2 = X then
      R.squareAvg Y l.1 l.2.1 l.2.2 V else 0 : ℝ) : 𝕜)

open Classical in
/-- The next polynomials at the anchor `Y` with the prefactors of the strength `B`, by support and
graph. -/
noncomputable def polyRaw (B : 𝕜) : TermFamily 𝕜 n Lattice := fun Y P X V =>
  ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) * ((∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    if Periods.plane.sites X = P ∧ R.graph Y r = X then
      R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0 : ℝ) : 𝕜)

/-! #### The new smooth errors -/

/-- `a_X - A a^E_X` for the direction `μ`: what remains of the affine coefficients at a key. The sum
over an anchor is zero. -/
noncomputable def slopeRest (μ : Fin 2) (Y : Lattice) (P : Finset Lattice)
    (X : Finset (EdgeOf Lattice)) : 𝕜 :=
  R.testSlope μ Y (R.raw Y P X) - R.shift * R.testSlope μ Y (R.energyRaw Y P X)

/-- The terms which are taken out of the raw errors: value, affine coefficient, energy and
polynomials (L2116-L2127). -/
noncomputable def counter : TermFamily 𝕜 n Lattice := fun Y P X V =>
  R.testValue (R.raw Y P X) + ∑ μ, R.slopeRest μ Y P X * (axisSquare μ Y V : 𝕜) +
    R.shift * R.energyRaw Y P X V +
    R.polyRaw R.strength Y P X V

open Classical in
/-- What the raw terms of low order are, up to small errors (L2064, L2084-L2095): a constant `d`
in the ball, the energy with the coefficient `c = b_- - b`, and the next polynomials with the
prefactors of `b_-`. -/
noncomputable def nominal (d c : 𝕜) : TermFamily 𝕜 n Lattice := fun Y P X V =>
  (if P = Periods.plane.ball R.M Y ∧ X = Periods.plane.bondsIn (Periods.plane.ball R.M Y) then d
    else 0) + c * R.energyRaw Y P X V + R.polyRaw ((R.b : 𝕜) + c) Y P X V

/-- **The new smooth errors** on the torus `T` with raw errors `F₁`; the plane is the case
`T = Periods.plane`, `F₁ = R.raw`. -/
noncomputable def smoothOn (T : Periods G) (F₁ : TermFamily 𝕜 n G) : TermFamily 𝕜 n G :=
  (F₁ - T.foldTerms R.counter).gather T R.M

/-! #### The mask changes -/

open Classical in
/-- The energy with its masks minus the masked terms of `energyRaw`, at the origin `Y`
(L2075-L2080): the clipped squares at the unit bonds against `c₀ r²/2` with the mask of the unit
bonds, and for each `(e, f, h)` the mask `a_e` against the mask of the graph. So a long bond costs
at most `2 d_* u'`, never `c₀ r²/2`. The support contains the ball, in which the mask `a_e` is
decided. -/
noncomputable def energyChange : ChangeFamily 𝕜 n Lattice := fun Y P V =>
  ((if P = Periods.plane.ball R.M Y then ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
      (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
        Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
      else 0) +
    ∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
      if Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P then
        (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (turned γ Y V) l.1 -
          Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
            R.rootPart Y l.1 l.2.1 l.2.2 (turned γ Y V)) / R.sym.card else 0 : ℝ)

/-- The mask changes of the bulk besides those of `gather`: the aligned values lose their masks, the
multiples of `S_Y` get the mask of the unit bonds, and the energy gets its own masks. -/
noncomputable def restChange : ChangeFamily 𝕜 n Lattice := fun Y P V =>
  ∑' X : Finset (EdgeOf Lattice), (R.testValue (R.raw Y P X) * (1 - Periods.plane.short R.u X V) +
    ∑ μ, R.slopeRest μ Y P X * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u X V)) +
    R.shift * R.energyChange Y P V

/-- All mask changes with support `P` on the torus `T` with raw errors `F₁`. -/
noncomputable def changeOn (T : Periods G) (F₁ : TermFamily 𝕜 n G) (P : Finset G)
    (V : Config G n) : 𝕜 :=
  ∑ Y ∈ P, ((F₁ - T.foldTerms R.counter).gatherChange T R.M R.u Y P V +
    T.foldChanges R.restChange Y P V)

/-- The supports of mask changes. -/
abbrev ChangeKey (T : Periods G) : Type := {P : Finset G // P.Nonempty ∧ T.Connected P}

/-- **The new signed weights** on the torus `T` with raw families `F₁, K₁`: the mask changes enter
the cover by p.exp.log/changes. -/
noncomputable def coverOn (T : Periods G) (F₁ : TermFamily 𝕜 n G) (K₁ : WeightFamily 𝕜 n G) :
    WeightFamily 𝕜 n G :=
  joinCover K₁ (fun P : ChangeKey T => P.1) fun P => R.changeOn T F₁ P.1

/-- **The new bulk data**, from the scalar `vol` and the weights `K₀` of Section 5. -/
noncomputable def bulk (vol : 𝕜) (K₀ : WeightFamily 𝕜 n Lattice) : BulkPart 𝕜 n where
  vol := vol - R.scalar
  smooth := R.smoothOn Periods.plane R.raw
  cover := R.coverOn Periods.plane R.raw K₀

end Restoration

/-! ### Densities with a strength in `𝕜` -/

open Classical in
/-- The density form with a strength in `𝕜`. For complex errors the output strength is complex
(L7019). -/
noncomputable def Periods.strengthForm [Fintype G] (T : Periods G) (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b : 𝕜) (u : ℝ) (a : PolyCoef) (vol : 𝕜)
    (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) (q : Config G n) : 𝕜 :=
  NormedSpace.exp (-b * (T.energy S i u q : 𝕜) - ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
      ((∑ o : G, ∑' r : Fin p.2 → Site 0 0 × Site 0 0, a p.1 p.2 r *
        if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q) then
          polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0 : ℝ) : 𝕜) +
    vol * Fintype.card G - ∑ o, ∑ P, ∑ X, if T.Short u X q then F o P X q else 0) *
      T.coverSum K u q

/-! ### The restoration of a step of Section 5 -/

namespace StepData

variable (X : StepData)

/-- The step with the input families `F, K` on the tori `T, T'`. -/
def onTorus {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G')
    (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) : StepOn 𝕜 n G G' :=
  { X with T := T, T' := T', F := F, K := K }

/-- The step of the plane with the input `D`. -/
def onPlane (D : BulkPart 𝕜 n) : StepOn 𝕜 n Lattice Lattice :=
  X.onTorus Periods.plane Periods.plane D.smooth D.cover

/-- The formal step with the exact kernels and the polynomials of the input: `d₂, d₄, α, ζ` and the
next polynomials. For a step of a tower it is `𝒯.out i`. -/
noncomputable def formalIn (n : ℕ) : FormalInput Lattice Lattice :=
  formalInput n X.S.c₀ X.sym X.g X.O X.poly Periods.plane Periods.plane

/-- See `formalIn`. -/
noncomputable def formalOut (n : ℕ) : FormalOutput := formalStep (X.formalIn n)

/-- **The restoration of a step** (l.step.restore) with the bulk input `D`. The next polynomials are
those of the formal step. -/
noncomputable def restoration (D : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v) :
    Restoration 𝕜 n where
  geom := X.S
  lvl := X.lvl + 1
  sym := X.sym
  poly := (X.formalOut n).poly
  b := X.b
  M := X.M'
  u := X.u'
  raw := (X.onPlane D).smoothOut
  e := e
  v := v
  frame := h

/-- **The bulk data of the output**: scalar, smooth errors and signed weights. -/
noncomputable def nextBulk (D : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v) : BulkPart 𝕜 n :=
  (X.restoration D h).bulk (X.volOut n D.vol) (X.onPlane D).coverOut

/-- `b_- - b = α + ζ/b` (L1998). -/
noncomputable def increment (n : ℕ) : ℝ := (X.formalOut n).α + (X.formalOut n).ζ / X.b

/-- The truncated kernels with the window covariance of a site far from all marks and from the
ends of its region: the kernels which the integrals of ordinary terms contain (L1206-L1208,
L1319). -/
noncomputable def shortO : StepOps Lattice Lattice :=
  { X.cutO with
    cov := fun x y => windowCov (X.cutO.gram Periods.plane.step X.S.c₀) Periods.plane.dist
      (planeBall x (3 * X.range + 3)) X.range 0 x y }

/-- The formal step with these kernels. -/
noncomputable def shortIn (n : ℕ) : FormalInput Lattice Lattice :=
  formalInput n X.S.c₀ X.sym X.g X.shortO X.poly Periods.plane Periods.plane

open Classical in
/-- The legs at the output `V` and the noise `Z`, seen from the block `Y` (L2040): the pole is
`V_Y`, and `v_{Y'} = g⁻¹ Π_{V_Y} V_{Y'}` for blocks `Y'` in the ball, zero for the others. -/
noncomputable def legs (Y : Lattice) (V : Config Lattice n) (Z : Lattice → Amb n) :
    Leg Lattice Lattice → Amb n :=
  legValue (V Y : Amb n) (fun Y' => if Y' ∈ Periods.plane.ball X.M' Y then
    X.eps⁻¹ • tang (V Y : Amb n) (V Y') else 0) Z

end StepData

namespace StepOn

variable {G' : Type} [AddCommGroup G']

/-- The raw terms with one old smooth error: singletons of the first power of a factor `smooth`. -/
noncomputable def smoothSingles (X : StepOn 𝕜 n G G') : TermFamily 𝕜 n G' :=
  X.selections.smoothPart X.T' X.u' fun c => ∃ o P, c = ⟨0, fun _ => {StepLabel.term .smooth o P 0}⟩

/-- **The map `𝒯`** (x.s67.smoothop, L1799-L1804): `∑_X 𝔼[χ_att χ_X f_X(q(Z))]` with the output
keys. Terms with support in the ball have the support and graph of the ball. The input errors are
`X.F`. -/
noncomputable def transfer (X : StepOn 𝕜 n G G') : TermFamily 𝕜 n G' :=
  X.smoothSingles.gather X.T' X.M'

end StepOn

/-! ### Norms and structure of families -/

section Classes

variable (T : Periods G)

/-- The anchored norm of L1801 is at most `δ` (the last field of `TermFamily.IsRegular`). -/
def TermFamily.NormLe (F : TermFamily 𝕜 n G) (r M : ℕ) (u s δ : ℝ) : Prop :=
  ∃ N : G → Finset G → Finset (EdgeOf G) → ℝ, (∀ o P X, T.JetLe r u o X (F o P X) (N o P X)) ∧
    ∀ o (S : Finset (Finset G × Finset (EdgeOf G))),
      ∑ p ∈ S, Real.exp (s * T.load M p.1) * N o p.1 p.2 ≤ δ

/-- The conditions of `TermFamily.IsRegular` without the bound. -/
structure TermFamily.IsLocal (F : TermFamily 𝕜 n G) (r : ℕ) (u : ℝ) : Prop where
  /-- the anchor lies in the graph, the graph in the support, and the support is connected -/
  supp : ∀ o P X, F o P X ≠ 0 → o ∈ T.sites X ∧ T.sites X ⊆ P ∧ T.Connected P
  /-- a term uses only the spins of its graph -/
  isLocal : ∀ o P X, DependsOn (F o P X) (T.sites X : Set G)
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ o P X (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F o P X (rotConfig g q) = F o P X q
  /-- joint smoothness -/
  smooth : ∀ o P X q, (∀ e ∈ X, ‖T.diff q e‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → G → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => F o P X (rotateSpins A z q)) 0

theorem TermFamily.isRegular_iff {F : TermFamily 𝕜 n G} {r M : ℕ} {u s δ : ℝ} :
    F.IsRegular T r M u s δ ↔ 0 < M ∧ F.IsLocal T r u ∧ F.NormLe T r M u s δ :=
  ⟨fun h => ⟨h.scale_pos, ⟨h.supp, h.isLocal, h.invariant, h.smooth⟩, h.bound⟩,
    fun h => ⟨h.1, h.2.1.supp, h.2.1.isLocal, h.2.1.invariant, h.2.1.smooth, h.2.2⟩⟩

end Classes

end SigmaModel

