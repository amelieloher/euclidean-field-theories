/-
Points and links follow the conventions of OpenAI's `YM/Space/Index.lean` and `YM/Lattice/Site.lean`
(Apache License 2.0); no code is copied from there.
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lattices: points, links, plaquettes, tori, distances

A lattice is given by its coordinate ring `R`: `ℤ` for `ℤ⁴`, `ZMod L` for the torus of side `L`.
Points are `Dir → R`; a link is a point and a direction (the positively oriented link from `x` to
`x + e_i`); a plaquette is a point and two directions `i < j`. Every link and every plaquette is
listed once, also on tori of side 1 and 2, where different labels can have the same end points.
-/

@[expose] public section

noncomputable section

namespace YMFlow

/-- The four coordinate directions (sections/01-results.tex:4, "a four-dimensional discrete torus"); the paper's
`x₁, …, x₄` are `x 0, …, x 3`. -/
abbrev Dir := Fin 4

/-- Points of the lattice with coordinate ring `R` (sections/01-results.tex:4, "four-dimensional discrete
torus"; `R = ℤ` for `ℤ⁴`). -/
abbrev Pt (R : Type) := Dir → R

/-- The link `(x,i)`. sections/02-construction.tex:8: "We write $(x,i)$ for the link from $x$ to $x+e_i$". -/
abbrev Link (R : Type) := Pt R × Dir

/-- Plaquettes `(x,i,j)` with `i < j`: the square `x → x+e_i → x+e_i+e_j → x+e_j → x`
(sections/01-results.tex:9, "the matrix $U(p)$ is the ordered product of $U$ around~$p$"). -/
abbrev Plaq (R : Type) := Pt R × {ij : Dir × Dir // ij.1 < ij.2}

/-- The torus of side `L` (sections/01-results.tex:4, "a four-dimensional discrete torus of side~$L$"). -/
abbrev Torus (L : ℕ+) := ZMod (L : ℕ)

variable {R : Type} [CommRing R]

/-- The unit vector `e_i` (sections/02-construction.tex:8). -/
def unit (i : Dir) : Pt R := Pi.single i 1

/-- The end point `x + e_i` of the link `(x,i)` (sections/02-construction.tex:8). -/
def Link.tgt (e : Link R) : Pt R := e.1 + unit e.2

/-- The four links on the boundary of the plaquette `(x,i,j)`, in the order of the holonomy:
`(x,i)`, `(x+e_i,j)`, `(x+e_j,i)`, `(x,j)`; the last two are traversed backwards (sections/01-results.tex:9, "the
ordered product of $U$ around~$p$"). -/
def Plaq.links (p : Plaq R) : Fin 4 → Link R :=
  ![(p.1, p.2.1.1), (p.1 + unit p.2.1.1, p.2.1.2), (p.1 + unit p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-! ## Distances

sections/02-construction.tex:8: "Distances are taken in the maximum norm." sections/06-linear.tex:10: "For links
$e=(x,i)$ and $e'=(x',i')$ we write $|e-e'|$ for $|x-x'|$". On a torus a coordinate difference is
measured by its representative of least absolute value (`ZMod.valMinAbs`). -/

/-- A coordinate ring together with the absolute value of a coordinate, a natural number: the usual
absolute value on `ℤ`, and on `ZMod L` the absolute value of the representative of least absolute
value. -/
class CoordAbs (R : Type) where
  /-- The absolute value of a coordinate. -/
  cabs : R → ℕ

/-- On `ℤ` the absolute value of a coordinate is the usual one. -/
instance : CoordAbs ℤ := ⟨Int.natAbs⟩

/-- On the torus of side `L` the absolute value of a coordinate is that of its representative of least
absolute value. -/
instance (L : ℕ+) : CoordAbs (Torus L) := ⟨fun a => (ZMod.valMinAbs a).natAbs⟩

variable [CoordAbs R]

/-- Distance of points in the maximum norm (sections/02-construction.tex:8). -/
def pdist (x y : Pt R) : ℕ := Finset.univ.sup fun i => CoordAbs.cabs (x i - y i)

/-- Distance of links, the distance of their base points (sections/06-linear.tex:10). -/
def ldist (e e' : Link R) : ℕ := pdist e.1 e'.1

/-- Diameter of a finite set of links, the largest distance `|e - e'|`, zero for the empty set
(sections/06-linear.tex:15: "where the diameter is the largest distance $|e_s-e_t|$"). -/
def sdiam [DecidableEq R] (X : Finset (Link R)) : ℕ :=
  (X ×ˢ X).sup fun ee => ldist ee.1 ee.2

/-- `d(X)`, the diameter of `X ∪ {0}` (sections/02-construction.tex:48: "If $d(X)$ is the diameter of
$X\cup\{0\}$"), for sets of links of `ℤ⁴`; the origin enters through its distance to the base
points. -/
def dOrigin (X : Finset (Link ℤ)) : ℕ :=
  max (sdiam X) (X.sup fun e => pdist e.1 0)

/-- The links of `ℤ⁴` within distance `ρ` of a link `(0,i)`: base point in `[-ρ, ρ]⁴`, any direction
(sections/02-construction.tex:20, "within distance $R_0b$ of the link~$e$"). -/
def ballLinks (ρ : ℕ) : Finset (Link ℤ) :=
  Fintype.piFinset (fun _ : Dir => Finset.Icc (-(ρ : ℤ)) ρ) ×ˢ Finset.univ

/-! ## Projection, periodic extension, translation, coarse points -/

/-- The projection of `ℤ⁴` onto the torus of side `L`; used for the periodic extension
(sections/02-construction.tex:48). -/
def proj (L : ℕ+) (x : Pt ℤ) : Pt (Torus L) := fun i => (x i : Torus L)

/-- The projection of links, the direction kept (sections/02-construction.tex:48). -/
def projLink (L : ℕ+) (e : Link ℤ) : Link (Torus L) := (proj L e.1, e.2)

/-- The periodic extension to `ℤ⁴` of a field on the torus of side `L` (sections/02-construction.tex:48,
"regarded as a periodic field on~$\Z^4$"; :24, "the periodic extension of~$U$"). -/
def periodic {G : Type} (L : ℕ+) (U : Link (Torus L) → G) : Link ℤ → G :=
  fun e => U (projLink L e)

/-- The translate `θ_x U` with `(θ_x U)_(y,i) = U_(y+x,i)` (sections/02-construction.tex:48, "$\theta_xU$ is
the field translated by~$x$"). A function of the links `X` of `θ_x U` reads the links `X + x` of `U`,
as in sections/05-proofs.tex:99 ("depends on the links $e+x$ if $F$ depends on the links~$e$"). -/
def translate {G : Type} (x : Pt R) (U : Link R → G) : Link R → G :=
  fun e => U (e.1 + x, e.2)

/-- The coarse point `y` of the torus of side `Lc` sits at the point `b y` of the torus of side
`Lf = b Lc` (sections/02-construction.tex:10: "We identify a point~$y$ of the torus with side $b$ times
smaller, which we call the coarse torus, with the point~$by$ of the original one"). -/
def coarsePt {b : ℕ} {Lc Lf : ℕ+} (_h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) : Pt (Torus Lf) :=
  fun i => ((b * (y i).val : ℕ) : Torus Lf)

/-- The position `(by, i)` in the fine torus of the coarse link `(y, i)`; used for distances
(sections/02-construction.tex:20). -/
def coarsePos {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (e : Link (Torus Lc)) :
    Link (Torus Lf) := (coarsePt h e.1, e.2)

/-- On `ℤ⁴` the coarse point `y` sits at `b y` (sections/02-construction.tex:10). -/
def coarseZ (b : ℕ) (y : Pt ℤ) : Pt ℤ := fun i => (b : ℤ) * y i

/-- The representative in `{0, …, L-1}⁴ ⊂ ℤ⁴` of a point of a torus; used for the translate by `b y`
(sections/02-construction.tex:24) and in the sum over `x ∈ Λ` (sections/02-construction.tex:48). -/
def liftPt {L : ℕ+} (x : Pt (Torus L)) : Pt ℤ := fun k => ((x k).val : ℤ)

/-- The lift to `ℤ⁴` of a torus link `e`, relative to an anchor link `e₀`: the base point `x - x₀`
with coordinates of least absolute value, the direction kept. For a set `X` of diameter at most a
tenth of the side and `e₀ ∈ X`, this identifies `X` with a set of links of `ℤ⁴`
(sections/02-construction.tex:60: "If the diameter of $X$ is at most one tenth of the side of~$\Lambda$, we
may regard $X$ as a set of links of~$\Z^4$"). -/
def liftNear {L : ℕ+} (e₀ e : Link (Torus L)) : Link ℤ :=
  (fun k => (e.1 k - e₀.1 k).valMinAbs, e.2)

end YMFlow
