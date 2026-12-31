import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Comparator Challenge `Main`

This module states `YMFlowChallenge.main` using Mathlib alone. Its vocabulary is the closure of the declarations of
the project that the statement reaches (324 declarations of 30 files), copied verbatim from the project's sources by
`Comparator/tools/gen_challenge.py`, with the namespace `YMFlow` renamed `YMFlowChallenge` in code (comments are
unchanged, so names in comments are the project's). Each file's declarations sit in their own section, with the
file's `namespace`, `section`, `variable` and `open` commands. One change to the text: the modifier `private` is
dropped (3 declarations), so that no name depends on the file (gen_challenge.py, step 5). Do not edit: regenerate.

The proof is left open here; `Comparator.Main.Solution` supplies it from the project's closed theorem
`YMFlowBridge.main`.
-/

/-! ### From `lean/YMFlow/Defs/Lattice.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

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

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Symmetry.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {R : Type} [CommRing R]

/-- A symmetry `x ↦ σ x + shift` of the lattice (sections/07-large.tex:8). -/
structure Sym (R : Type) where
  /-- The permutation of the coordinates: coordinate `i` of `x` becomes coordinate `perm i`. -/
  perm : Equiv.Perm Dir
  /-- `true` means that coordinate `k` of the image is reflected. -/
  flip : Dir → Bool
  /-- The translation. -/
  shift : Pt R

/-- The sign `±1` of the image coordinate `k` (sections/07-large.tex:8). -/
def Sym.sgn (Θ : Sym R) (k : Dir) : R := if Θ.flip k then -1 else 1

/-- The action on points: `(Θ x)_k = ± x_{perm⁻¹ k} + shift_k` (sections/07-large.tex:8). -/
def Sym.apply (Θ : Sym R) (x : Pt R) : Pt R :=
  fun k => Θ.sgn k * x (Θ.perm.symm k) + Θ.shift k

/-- The image of the link `(x,i)`, as a positively oriented link together with `true` if the
orientation is kept. The link from `x` to `x+e_i` goes to the link from `Θx` to `Θx ± e_j`,
`j = perm i`; if the sign is `-1`, this is the link `(Θx - e_j, j)` traversed backwards (sections/07-large.tex:6-8). -/
def Sym.applyLink (Θ : Sym R) (e : Link R) : Link R × Bool :=
  let j := Θ.perm e.2
  if Θ.flip j then ((Θ.apply e.1 - unit j, j), false) else ((Θ.apply e.1, j), true)

/-- The field `U^Θ` with `U^Θ(x → x') = U(Θx → Θx')` (sections/07-large.tex:8), with
`U(x' → x) = U(x → x')⁻¹` (sections/07-large.tex:6). -/
def Sym.pull {G : Type} [Group G] (Θ : Sym R) (U : Link R → G) : Link R → G :=
  fun e => if (Θ.applyLink e).2 then U (Θ.applyLink e).1 else (U (Θ.applyLink e).1)⁻¹

/-- The lift of a symmetry of the coarse torus to the fine torus of side `Lf = b Lc`: the same
signed permutation, the shift multiplied by `b`. These are the symmetries of the fine torus "which
map the points of the coarse torus to themselves" (sections/02-construction.tex:22). -/
def Sym.lift {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (Θ : Sym (Torus Lc)) :
    Sym (Torus Lf) :=
  ⟨Θ.perm, Θ.flip, coarsePt h Θ.shift⟩

/-- The reflection `x₄ ↦ -x₄` of `ℤ⁴` (sections/05-proofs.tex:143, "the reflection $x_4\mapsto-x_4$"). -/
def reflect4 : Sym ℤ := ⟨1, fun k => decide (k = 3), 0⟩

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Group.lean` -/

section

section

noncomputable section

open Matrix

namespace YMFlowChallenge

/-- `SU(N)`, the group of unitary `N × N` complex matrices of determinant one (the paper's macro `\SU`,
`macros.tex:8`). -/
abbrev SU (N : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin N) ℂ)

variable {N : ℕ}

/-- `ρ(V) = 1 - N⁻¹ Re tr V` (sections/01-results.tex:7). -/
def rho (V : SU N) : ℝ := 1 - ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N

/-- `|V| = (2ρ(V))^{1/2}` (sections/02-construction.tex:8). -/
def absSU (V : SU N) : ℝ := Real.sqrt (2 * rho V)

/-- The Borel sets of `SU(N)`, on which the Haar measure lives (sections/01-results.tex:9). -/
instance : MeasurableSpace (SU N) := borel _

/-- The measurable sets of `SU(N)` are its Borel sets. -/
instance : BorelSpace (SU N) := ⟨rfl⟩

/-- `SU(N)` is compact: every entry of a unitary matrix has absolute value at most one, and
`SU(N)` is the intersection of the closed sets `unitary` and `{det = 1}`. -/
theorem isCompact_specialUnitaryGroup (N : ℕ) :
    IsCompact (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
      (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) ∩
        {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
    Set.ext fun _ => Matrix.mem_specialUnitaryGroup_iff
  have hdet : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => A.det := continuous_id.matrix_det
  refine hK.of_isClosed_subset ?_ fun A hA => ?_
  · rw [hS]
    exact (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).inter
      (isClosed_eq hdet continuous_const)
  · have hU := (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
    exact fun i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)

/-- The conjugate transpose is continuous on `SU(N)`. -/
instance : ContinuousStar (SU N) where
  continuous_star := continuous_induced_rng.mpr continuous_subtype_val.star

/-- The inverse, the conjugate transpose, is continuous on `SU(N)`. -/
instance : ContinuousInv (SU N) where
  continuous_inv := continuous_star

/-- `SU(N)` is a topological group. -/
instance instTopGroupSU : IsTopologicalGroup (SU N) where

/-- `SU(N)` is a compact space. -/
instance instCompactSU : CompactSpace (SU N) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup N)

/-- `SU(N)` is second countable (a subspace of `Fin N → Fin N → ℂ`). Needed for the Borel sets of
products of copies of `SU(N)`. -/
instance instSecondCountableSU : SecondCountableTopology (SU N) := by
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ))

/-- The Haar probability measure of `SU(N)` (sections/01-results.tex:9): Mathlib's Haar measure normalised
by giving the whole group, the compact set `⊤`, mass one. -/
def haarSU (N : ℕ) : MeasureTheory.Measure (SU N) := MeasureTheory.Measure.haarMeasure ⊤

/-- The traceless skew-Hermitian matrices, as a real subspace: the Lie algebra of `SU(N)`
(sections/02-construction.tex:8). -/
def lieSub (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | star X = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨hX, tX⟩ ⟨hY, tY⟩
    exact ⟨by rw [star_add, hX, hY, neg_add], by rw [trace_add, tX, tY, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, tX⟩
    refine ⟨?_, ?_⟩
    · rw [star_smul, hX, smul_neg, star_trivial]
    · rw [trace_smul, tX, smul_zero]

/-- The Lie algebra `𝔰𝔲(N)` (sections/02-construction.tex:8). A type synonym, so that only the instances below apply
to it. -/
def Lie (N : ℕ) : Type := ↥(lieSub N)

/-- The addition of the Lie algebra, that of matrices. -/
instance : AddCommGroup (Lie N) := inferInstanceAs (AddCommGroup ↥(lieSub N))

/-- The multiplication by real numbers of the Lie algebra, that of matrices. -/
instance : Module ℝ (Lie N) := inferInstanceAs (Module ℝ ↥(lieSub N))

/-- The matrix of an element of the Lie algebra (auxiliary; no counterpart in the paper). -/
def Lie.mat (X : Lie N) : Matrix (Fin N) (Fin N) ℂ := (X : ↥(lieSub N)).1

/-- The inner product `-N⁻¹ Re tr(XY)` (sections/02-construction.tex:8). -/
def lieInner (X Y : Lie N) : ℝ := -((X.mat * Y.mat).trace).re / N

open scoped ComplexOrder in
/-- For a skew-Hermitian matrix `X`, `-tr(X X) = tr(Xᴴ X)` has nonnegative real part and zero
imaginary part, and it vanishes only for `X = 0`. -/
theorem neg_trace_sq_skew {X : Matrix (Fin N) (Fin N) ℂ} (hX : star X = -X) :
    0 ≤ (-(X * X).trace).re ∧ (-(X * X).trace).im = 0 ∧ ((-(X * X).trace).re = 0 → X = 0) := by
  have h1 : -(X * X).trace = (Xᴴ * X).trace := by
    have : Xᴴ = -X := hX
    rw [this, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : 0 ≤ (Xᴴ * X).trace := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [h1]
  obtain ⟨h3, h4⟩ := Complex.nonneg_iff.mp h2
  refine ⟨h3, h4.symm, fun h => ?_⟩
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext h (h4.symm))

/-- The inner product `-N⁻¹ Re tr(XY)` of sections/02-construction.tex:8 as an inner product
structure: symmetry is `tr(XY) = tr(YX)`, positivity and definiteness are `neg_trace_sq_skew`. -/
@[implicit_reducible]
def lieCore : InnerProductSpace.Core ℝ (Lie N) where
  inner := lieInner
  conj_inner_symm X Y := by
    simp only [conj_trivial, lieInner, Matrix.trace_mul_comm Y.mat X.mat]
  re_inner_nonneg X := by
    have hX : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
    have := (neg_trace_sq_skew hX).1
    simp only [RCLike.re_to_real, lieInner]
    exact div_nonneg this (Nat.cast_nonneg N)
  add_left X Y Z := by
    simp only [lieInner]
    have : (X + Y).mat = X.mat + Y.mat := rfl
    rw [this, Matrix.add_mul, Matrix.trace_add, Complex.add_re, neg_add, add_div]
  smul_left X Y r := by
    simp only [lieInner, conj_trivial]
    have : (r • X).mat = r • X.mat := rfl
    rw [this, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  definite X hX := by
    have hX' : -((X.mat * X.mat).trace).re / N = 0 := hX
    have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
    have hm : X.mat = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        ext i
        exact i.elim0
      · refine (neg_trace_sq_skew hs).2.2 ?_
        rcases div_eq_zero_iff.mp hX' with h'' | h''
        · simpa using h''
        · exact absurd h'' (Nat.cast_ne_zero.mpr h.ne')
    exact Subtype.ext hm

/-- The norm `|X| = ⟨X, X⟩^{1/2}` of the Lie algebra, given by the inner product `lieCore`. -/
instance : NormedAddCommGroup (Lie N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Lie N) _ _ _ lieCore

/-- The Lie algebra with the inner product `-N⁻¹ Re tr(XY)`. -/
instance : InnerProductSpace ℝ (Lie N) := InnerProductSpace.ofCore lieCore.toCore

/-- The Lie algebra has finite dimension. -/
instance : FiniteDimensional ℝ (Lie N) := inferInstanceAs (FiniteDimensional ℝ ↥(lieSub N))

section Det

open NormedSpace Finset

open scoped Matrix.Norms.Frobenius

/-- A permutation other than the identity moves some point other than `i`. -/
lemma moved_twice {α : Type} (σ : Equiv.Perm α) (h : σ ≠ 1) (i : α) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! fix
  apply h
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (fix _ hn))
  exact fix j hj

/-- Jacobi's formula at the identity (adapted from `formal/SpecialUnitary.lean`). -/
lemma det_tangent {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hf : HasDerivAt f X 0) (h0 : f 0 = 1) : HasDerivAt (fun t => (f t).det) X.trace 0 := by
  let term (σ : Equiv.Perm (Fin N)) (t : ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f t (σ i) i
  have der (i j : Fin N) : HasDerivAt (fun t => f t i j) (X i j) 0 :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt _ hf
  have summand (σ : Equiv.Perm (Fin N)) :
      HasDerivAt (term σ) (if σ = 1 then X.trace else 0) 0 := by
    have mul := HasDerivAt.fun_finsetProd (u := univ) (f := fun i t => f t (σ i) i)
      (f' := fun i => X (σ i) i) (fun i _ => der (σ i) i)
    have h := mul.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    unfold term
    by_cases id : σ = 1
    · subst σ
      simpa [h0, Matrix.trace, Matrix.one_apply] using h
    · have off (i : Fin N) : (∏ j ∈ univ.erase i, f 0 (σ j) j) = 0 := by
        obtain ⟨j, hj, hσ⟩ := moved_twice σ id i
        exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (by simp [h0, one_apply, hσ])
      simpa [id, off] using h
  have total := HasDerivAt.fun_sum (u := univ) (fun σ _ => summand σ)
  simp only [sum_ite_eq', mem_univ, if_true] at total
  refine total.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact Matrix.det_apply' (f t)

/-- The derivative of `t ↦ det (exp (t X))` at `0` is `tr X` (adapted from
`formal/SpecialUnitary.lean`). -/
lemma derivative_det_exp (X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => (exp (t • X)).det) X.trace 0 :=
  det_tangent (f := fun t : ℝ => exp (t • X))
    (by simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)) (by simp)

/-- `det (exp (t X)) = 1` for a traceless matrix `X` (adapted from `formal/SpecialUnitary.lean`). -/
theorem det_exp_smul (X : Matrix (Fin N) (Fin N) ℂ) (hx : X.trace = 0) (t : ℝ) :
    (exp (t • X)).det = 1 := by
  let f (z : ℝ) := (exp (z • X)).det
  have atZero : HasDerivAt f (0 : ℂ) 0 := by rw [← hx]; exact derivative_det_exp X
  have all (r : ℝ) : HasDerivAt f 0 r := by
    have shift : HasDerivAt (fun x : ℝ => x - r) 1 r := (hasDerivAt_id' r).sub_const r
    have along : HasDerivAt f 0 (r - r) := by simpa using atZero
    have g := (along.scomp (h := fun x : ℝ => x - r) r shift).const_mul (f r)
    rw [smul_zero, mul_zero] at g
    apply g.congr_of_eventuallyEq
    filter_upwards with x
    change (exp (x • X)).det = (exp (r • X)).det * (exp ((x - r) • X)).det
    rw [← Matrix.det_mul]
    apply congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A.det)
    calc
      _ = exp (r • X + (x - r) • X) := by rw [← add_smul, add_sub_cancel]
      _ = _ := exp_add_of_commute (((Commute.refl X).smul_left r).smul_right (x - r))
  have eq := is_const_of_deriv_eq_zero (f := f) (fun x => (all x).differentiableAt)
    (fun x => (all x).deriv) t 0
  simpa [f] using eq

/-- `exp X ∈ SU(N)` for `X` in the Lie algebra. -/
theorem exp_mem_SU (X : Lie N) :
    NormedSpace.exp X.mat ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
  have ht : X.mat.trace = 0 := (X : ↥(lieSub N)).2.2
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hs)
  · simpa using det_exp_smul X.mat ht 1

end Det

/-- The exponential map `𝔰𝔲(N) → SU(N)`, with its proof of membership (no default value)
(sections/02-construction.tex:26, 60; sections/07-large.tex:20, "$\exp(A)U$ is the field with the links $\exp(A_e)U_e$"). -/
def expSU (X : Lie N) : SU N := ⟨NormedSpace.exp X.mat, exp_mem_SU X⟩

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Field.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {R : Type} [CommRing R] {N : ℕ}

/-- A field with values in `G` on the lattice with coordinate ring `R` (sections/01-results.tex:4). -/
abbrev Field (R G : Type) := Link R → G

/-- A gauge transformation, a function from the points to `SU(N)` (sections/01-results.tex:11). -/
abbrev Gauge (R : Type) (N : ℕ) := Pt R → SU N

/-- The gauge action `(gU)(x,i) = g(x) U(x,i) g(x+e_i)⁻¹` (sections/01-results.tex:11). -/
def gaugeAct (g : Gauge R N) (U : Field R (SU N)) : Field R (SU N) :=
  fun e => g e.1 * U e * (g e.tgt)⁻¹

/-- The holonomy `U(p)`, the ordered product around the plaquette `(x,i,j)`:
`U(x,i) U(x+e_i,j) U(x+e_j,i)⁻¹ U(x,j)⁻¹` (sections/01-results.tex:9). -/
def hol (U : Field R (SU N)) (p : Plaq R) : SU N :=
  U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ *
    (U (p.1, p.2.1.2))⁻¹

/-- `exp(A)U`, the field with the links `exp(A_e) U_e` (sections/07-large.tex:20). -/
def expMul (A : Field R (Lie N)) (U : Field R (SU N)) : Field R (SU N) :=
  fun e => expSU (A e) * U e

/-- `exp(A)`, the field `exp(A)·1` (sections/02-construction.tex:26, "$Q_e(\exp(tA),\omega)$"). -/
def expField (A : Field R (Lie N)) : Field R (SU N) := fun e => expSU (A e)

/-- The gradient `(∇ψ)_(x,i) = ψ(x+e_i) - ψ(x)` (sections/02-construction.tex:8). -/
def grad {M : Type} [AddCommGroup M] (ψ : Pt R → M) : Field R M :=
  fun e => ψ e.tgt - ψ e.1

/-- `(curl A)(p)`: the sum of `A` around `p`, with a minus sign on the links traversed backwards
(sections/01-results.tex:11). -/
def curl {M : Type} [AddCommGroup M] (A : Field R M) (p : Plaq R) : M :=
  A (p.1, p.2.1.1) + A (p.1 + unit p.2.1.1, p.2.1.2) - A (p.1 + unit p.2.1.2, p.2.1.1) -
    A (p.1, p.2.1.2)

/-- A function of the field depends only on the links in `X`: fields which agree on `X` give the
same value (sections/02-construction.tex:48, "a function of the links in~$X$"). -/
def DependsOn {α β : Type} (f : (Link R → α) → β) (X : Set (Link R)) : Prop :=
  ∀ U U', (∀ e ∈ X, U e = U' e) → f U = f U'

/-- Invariance under gauge transformations (sections/02-construction.tex:42, "invariant under gauge
transformations"). -/
def GaugeInv (f : Field R (SU N) → ℝ) : Prop := ∀ g U, f (gaugeAct g U) = f U

/-- Invariance under the symmetries of the lattice (sections/02-construction.tex:42, "and under the
symmetries of the torus"; symmetries as in sections/07-large.tex:8). -/
def SymInv (f : Field R (SU N) → ℝ) : Prop := ∀ (Θ : Sym R) U, f (Θ.pull U) = f U

/-- The plaquettes within distance `r` of the link `e`: all four boundary links of the plaquette
are within distance `r` of `e` (sections/02-construction.tex:24, "every plaquette $p$ within distance $R_0b$
of~$e$"; link distance as in sections/06-linear.tex:10). The paper does not define the distance of a plaquette
and a link; this is a convention. Of the two usual readings (all four boundary links within the
distance, or at least one), it gives the smaller set, so that a hypothesis "`|U(p)| ≤ δ₀` for these
plaquettes" is the weaker one. -/
def plaqNear [CoordAbs R] (e : Link R) (r : ℕ) : Set (Plaq R) :=
  {p | ∀ k, ldist (p.links k) e ≤ r}

/-- The field equal to `a` on the finite set `X` of links and to `0` elsewhere. Used to vary a
field along the links of `X` (sections/02-construction.tex:60, "$A\mapsto E_X(\exp(A)U)$"). -/
def extendZero [DecidableEq R] {M : Type} [Zero M] (X : Finset (Link R)) (a : X → M) :
    Field R M :=
  fun e => if h : e ∈ X then a ⟨e, h⟩ else 0

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Deriv.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The function `a ↦ f(exp(a) U)` of the variables `a : X → Lie N` on the links of `X`
(sections/02-construction.tex:60, "$A\mapsto E_X(\exp(A)U)$"). -/
def chart (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) :
    (X → Lie N) → ℝ :=
  fun a => f (expMul (extendZero X a) U)

/-- `D^j f(U)` along the links of `X`: the `j`-th derivative of `A ↦ f(exp(A)U)` at `A = 0`
(sections/02-construction.tex:60). -/
def derivX (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => (X → Lie N)) ℝ :=
  iteratedFDeriv ℝ j (chart f X U) 0

/-- `‖D^j f‖_∞`, the supremum over all fields of the norm of `D^j f(U)` (sections/02-construction.tex:58-60).
In `ℝ≥0∞`, so that an unbounded family has the value `∞`. -/
def supDeriv (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (j : ℕ) : ℝ≥0∞ :=
  ⨆ U, (‖derivX f X U j‖₊ : ℝ≥0∞)

/-- `‖f‖_{C^j}`, the largest of `‖D^i f‖_∞`, `i ≤ j` (sections/07-large.tex:30). -/
def cNorm (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (j : ℕ) : ℝ≥0∞ :=
  ⨆ i ∈ Finset.range (j + 1), supDeriv f X i

/-- `f` has `k` continuous derivatives in the links of `X`, at every field: the chart at every
field `U` is `C^k` near `0` (sections/02-construction.tex:56, "it has six continuous derivatives"; `k = ⊤`
for "smooth", sections/02-construction.tex:48). -/
def IsCk (k : WithTop ℕ∞) (f : Field R (SU N) → ℝ) (X : Finset (Link R)) : Prop :=
  ∀ U, ContDiffAt ℝ k (chart f X U) 0

/-- The chart `a ↦ g(exp(a) U)` of a function `g` with values in `SU(N)`, in the matrix entries; for the
derivatives of `Q` near flat fields (sections/02-construction.tex:24). -/
def chartSU (g : Field R (SU N) → SU N) (X : Finset (Link R)) (U : Field R (SU N)) :
    (X → Lie N) → (Fin N → Fin N → ℂ) :=
  fun a s t => (g (expMul (extendZero X a) U) : Matrix (Fin N) (Fin N) ℂ) s t

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Symbol.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {N : ℕ}

/-- A real kernel on the links of `ℤ⁴`; it acts on each component of a field,
`(K A)_e = ∑_{e'} K(e,e') A_{e'}` (sections/06-linear.tex:10). -/
abbrev Kern := Link ℤ → Link ℤ → ℝ

/-- The quadratic form `⟨A, K A⟩ = ∑_{e,e'} A_e K(e,e') A_{e'}` of a finitely supported real field
(sections/02-construction.tex:52). Part (ii) of Definition d.admissible tests it on such fields only, so both
sums are finite sums over the support of `A`. -/
def Kern.quad (K : Kern) (A : Link ℤ →₀ ℝ) : ℝ :=
  ∑ e ∈ A.support, ∑ e' ∈ A.support, A e * K e e' * A e'

/-- The plaquettes of `ℤ⁴` which have a boundary link in the finite set `S` (auxiliary: the finite
set over which `curlSq` sums). A plaquette `(y,i,j)`
has the link `e = (x,k)` on its boundary only if `y` is `x`, `x - e_i` or `x - e_j`; the
candidates are listed this way and then filtered. -/
def plaqAround (S : Finset (Link ℤ)) : Finset (Plaq ℤ) :=
  (S.biUnion fun e => (Finset.univ : Finset (Fin 3 × {ij : Dir × Dir // ij.1 < ij.2})).image
      fun q => (e.1 - ![0, unit q.2.1.1, unit q.2.1.2] q.1, q.2)).filter
    fun p => ∃ k, p.links k ∈ S

/-- `‖curl A‖² = ∑_p (curl A)(p)²` of a finitely supported real field (sections/02-construction.tex:52), every
plaquette once. The curl vanishes on the plaquettes without a boundary link in the support of `A`, so
the sum is the finite sum over `plaqAround A.support` (`curlSq_eq_tsum` in `Proofs/Convergence.lean`
proves that it equals the sum over all plaquettes). -/
def curlSq (A : Link ℤ →₀ ℝ) : ℝ := ∑ p ∈ plaqAround A.support, curl (⇑A) p ^ 2

/-- The scalar part of a function `F(e,e')[X,Y]` of two links and two elements of the Lie algebra:
the average of `F(e,e')[t_a, t_a]` over Mathlib's standard orthonormal basis `(t_a)` of the Lie
algebra (for the inner product `-N⁻¹ Re tr(XY)`). The formula is defined for every `F`, and for a
general `F` it is just this basis average. It is used on one kind of input only: the second
derivative at the flat field of a family `a_X` (`LocalTerms.kernel`), a bilinear form in `X, Y` for each
pair of links. For a bilinear form the average does not depend on the orthonormal basis, and when
`F(e,e')[X,Y] = K(e,e') ⟨X,Y⟩` (the form acts in the same way on each component,
sections/03-perturbative.tex:14) it is `K(e,e')`; for `N ≥ 2` the dimension `N² - 1` is positive. These
two facts are standard and not proved in Lean. -/
def scalarPart (F : Link ℤ → Link ℤ → Lie N → Lie N → ℝ) : Kern := fun e e' =>
  (Module.finrank ℝ (Lie N) : ℝ)⁻¹ *
    ∑ a, F e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a)

/-- `h_i(k) = e^{i k_i} - 1`, the symbol of the gradient (sections/06-linear.tex:19). -/
def hvec (k : Dir → ℝ) : Dir → ℂ := fun i => Complex.exp (Complex.I * k i) - 1

/-- `|h(k)|² = ∑_i |h_i(k)|²` (sections/06-linear.tex:21). -/
def hsq (k : Dir → ℝ) : ℝ := ∑ i, Complex.normSq (hvec k i)

/-- `K̂₀ = |h|² - h h*`, the symbol of `curl* curl` (sections/06-linear.tex:21). -/
def symbolK0 (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  (hsq k : ℂ) • (1 : Matrix Dir Dir ℂ) - Matrix.vecMulVec (hvec k) (star (hvec k))

/-- The norm of a `4 × 4` complex matrix used in `|K̂(k) - K̂₀(k)| ≤ C|k|³` (sections/02-construction.tex:52):
the largest absolute value of an entry (the paper does not fix the norm; the largest entry and the
Euclidean operator norm differ by at most the factor 4). -/
def mnorm (M : Matrix Dir Dir ℂ) : ℝ := ‖(fun i j => M i j : Dir → Dir → ℂ)‖

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/LocalTerms.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {N : ℕ}

/-- A family of local functions: the functions `a_X`, one for each finite set `X` of links of `ℤ⁴`, with
the conditions of part (i) of Definition d.admissible for the positive rate `c` and the bounds `C_j`
(sections/02-construction.tex:48, 70). -/
structure LocalTerms (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) where
  /-- The rate is positive: "Here $c$, $C$ and $C_j$ are positive constants"
  (sections/02-construction.tex:70). -/
  c_pos : 0 < c
  /-- `a_X`. -/
  a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ
  /-- "a function of the links in~$X$". -/
  dep : ∀ X, DependsOn (a X) (X : Set (Link ℤ))
  /-- "$a_X$ is a smooth ... function of the links in~$X$". -/
  smooth : ∀ X, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X
  /-- "$a_X$ is a ... gauge invariant function". -/
  gauge : ∀ X, GaugeInv (a X)
  /-- "$\sum_X\exp(c\,d(X))\,\|a_X\|_{C^j}\le C_j$ for every~$j$", the sum in `ℝ≥0∞`. -/
  summable : ∀ j, (∑' X : Finset (Link ℤ),
    ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (a X) X j) ≤ ENNReal.ofReal (Cj j)

namespace LocalTerms

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- `W(U) = ∑_{x ∈ Λ} ∑_X a_X(θ_x U)` on the torus of side `L`, `U` regarded as a periodic field
(sections/02-construction.tex:48). The inner sum converges absolutely (`summable_onTorus`). -/
def onTorus (W : LocalTerms N c Cj) {L : ℕ+} (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ x : Pt (Torus L), ∑' X : Finset (Link ℤ), W.a X (translate (liftPt x) (periodic L U))

/-- The index set of the sum which gives the second derivative at the links `e`, `e'`: the pairs
`(x, X)` of a point and a finite set of links with `e - x ∈ X` and `e' - x ∈ X`. -/
abbrev HessIdx (e e' : Link ℤ) : Type :=
  {t : Pt ℤ × Finset (Link ℤ) // (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}

/-- The term `(x, X)` of the second derivative: the second derivative at the flat field of `a_X`,
in the direction `X'` at the link `e - x` and `Y'` at the link `e' - x`. -/
def hessTerm (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) (t : HessIdx e e') : ℝ :=
  derivX (W.a t.1.2) t.1.2 1 2
    ![Pi.single ⟨(e.1 - t.1.1, e.2), t.2.1⟩ X', Pi.single ⟨(e'.1 - t.1.1, e'.2), t.2.2⟩ Y']

/-- The second derivative at the flat field of `W` on fields on `ℤ⁴`, in the direction `X'` at the
link `e` and `Y'` at the link `e'` (sections/02-construction.tex:50). The term `(x, X)` is `a_X(θ_x U)`, a
function of the links `X + x`; at the flat field its derivative at the links `e`, `e'` is the
derivative of `a_X` at `e - x`, `e' - x`. Only the terms with `e - x ∈ X` and `e' - x ∈ X`
contribute. The sum converges absolutely (`summable_hessian`). -/
def hessian (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) : ℝ :=
  ∑' t : HessIdx e e', W.hessTerm e e' X' Y' t

/-- The real kernel `K` of part (ii) of Definition d.admissible: the scalar part of the second
derivative (sections/02-construction.tex:50; sections/03-perturbative.tex:14). -/
def kernel (W : LocalTerms N c Cj) : Kern := scalarPart W.hessian

/-- The Fourier symbol of the kernel (sections/06-linear.tex:19): with `(K A)_(x,i) = ∑ K((x,i),(x',i')) A_(x',i')`
the plane wave `e^{ik·x'} v` is mapped to `e^{ik·x} K̂(k) v` with
`K̂(k)_{ii'} = ∑_z K((0,i),(z,i')) e^{ik·z}`. The kernel is translation invariant (the second
derivative is a sum over all translates; proved on paper by the substitution `x ↦ x + v`, not in
Lean). Each entry converges absolutely (`summable_symbol_row`). -/
def symbol (W : LocalTerms N c Cj) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => ∑' z : Pt ℤ,
    (W.kernel (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))

end LocalTerms

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Admissible.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ}

/-- The bounds of part (ii) of Definition d.admissible for the kernel `K` of the family `W` (the scalar
part of its second derivative at the flat field) (sections/02-construction.tex:52): `c ‖curl A‖² ≤ ⟨A,KA⟩ ≤ C ‖curl A‖²` for
finitely supported real fields `A`, and `|K̂(k) - K̂₀(k)| ≤ C |k|³` with the largest entry of the
matrix (`mnorm`) and the largest coordinate of `k` (the norm of `Dir → ℝ`). -/
def SecondDerivBounds {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (C : ℝ) : Prop :=
  (∀ A : Link ℤ →₀ ℝ, c * curlSq A ≤ W.kernel.quad A ∧ W.kernel.quad A ≤ C * curlSq A) ∧
  ∀ k : Dir → ℝ, mnorm (W.symbol k - symbolK0 k) ≤ C * ‖k‖ ^ 3

/-- The field `A` on a set `X` of links of a torus is affine: its components are affine functions on
`X`, with `X` regarded as a set of links of `ℤ⁴` through the lifts relative to the anchor `e₀`
(sections/02-construction.tex:60), that is `A_(x,i) = v_i + ∑_k x_k w_{i,k}` at the lifted base
point `x`. -/
def IsAffineLift {L : ℕ+} {X : Finset (Link (Torus L))} (e₀ : Link (Torus L)) (A : X → Lie N) :
    Prop :=
  ∃ (v : Dir → Lie N) (w : Dir → Dir → Lie N),
    ∀ e : X, A e = v e.1.2 + ∑ k, ((liftNear e₀ e.1).1 k : ℝ) • w e.1.2 k

/-- The data of Definition d.admissible: the objects `τ`, `W`, `E` which show that `H` is an admissible
energy with coefficient `α` on the torus of side `L`, with the constants `c`, `C`, `C_j`
(sections/02-construction.tex:40-71). -/
structure AdmissibleData (N : ℕ) (c C : ℝ) (Cj : ℕ → ℝ) (L : ℕ+) (α : ℝ)
    (H : Field (Torus L) (SU N) → ℝ) where
  /-- "let $\alpha\ge3$" (sections/02-construction.tex:42). -/
  three_le : 3 ≤ α
  /-- "let $H$ be a continuous function of the gauge field" (sections/02-construction.tex:42). -/
  continuous : Continuous H
  /-- "a number $\tau$ with $c\le\tau\,\alpha^{1/2}\exp(-(\log\log\alpha)^2)\le C$"
  (sections/02-construction.tex:44). -/
  τ : ℝ
  tau_bounds : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ∧
    τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ C
  /-- (i) "$W(U)=\sum_{x\in\Lambda}\sum_Xa_X(\theta_xU)$ ... $a_X$ is a smooth gauge invariant
  function of the links in~$X$ ... $\sum_X\exp(c\,d(X))\,\|a_X\|_{C^j}\le C_j$ for every~$j$"
  (sections/02-construction.tex:48); the conditions are part of the type `LocalTerms N c Cj`. -/
  W : LocalTerms N c Cj
  /-- "functions $W$ and $E$ of the field, invariant under gauge transformations and under the
  symmetries of the torus" (sections/02-construction.tex:42). -/
  W_inv : GaugeInv (W.onTorus (L := L)) ∧ SymInv (W.onTorus (L := L))
  /-- (ii) "The second derivative at the flat field of the function $W$ on fields on~$\Z^4$ is a
  quadratic form $\ip A{KA}$ with $c\,\|\curl A\|^2\le\ip A{KA}\le C\,\|\curl A\|^2$,
  $|\hat K(k)-\hat K_0(k)|\le C|k|^3$" (sections/02-construction.tex:50-54), for the scalar part `K` of the
  second derivative. -/
  W_second : SecondDerivBounds W C
  /-- (iii) "$E=\sum_XE_X$, where $X$ runs over the sets of links of~$\Lambda$"
  (sections/02-construction.tex:56). -/
  E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ
  /-- `E` is invariant (sections/02-construction.tex:42). -/
  E_inv : GaugeInv (fun U => ∑ X, E X U) ∧ SymInv (fun U => ∑ X, E X U)
  /-- "The function $E_X$ is gauge invariant" (sections/02-construction.tex:56). -/
  E_gauge : ∀ X, GaugeInv (E X)
  /-- "it depends only on the links in~$X$" (sections/02-construction.tex:56). -/
  E_dep : ∀ X, DependsOn (E X) (X : Set (Link (Torus L)))
  /-- "it has six continuous derivatives" (sections/02-construction.tex:56). -/
  E_smooth : ∀ X, IsCk 6 (E X) X
  /-- "and it vanishes at the flat field" (sections/02-construction.tex:56). -/
  E_flat : ∀ X, E X 1 = 0
  /-- "For every link~$e$ and every $j\le6$, $\sum_{X\ni e}\exp\big(\frac{c\,\mathrm{diam}(X)}
  {(\log\alpha)^2}\big)\,\tau^j\,\|D^jE_X\|_\infty\le\alpha^{-1-c}$" (sections/02-construction.tex:56-58). -/
  E_bound : ∀ (e : Link (Torus L)) (j : ℕ), j ≤ 6 →
    (∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
      ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * τ ^ j) * supDeriv (E X) X j)
      ≤ ENNReal.ofReal (α ^ (-1 - c))
  /-- "If the diameter of $X$ is at most one tenth of the side of~$\Lambda$, we may regard $X$ as a
  set of links of~$\Z^4$. In this case the second derivative of $E_X$ at the flat field vanishes on
  every pair of fields whose components are affine functions on~$X$" (sections/02-construction.tex:60). The
  lift is taken relative to any link `e₀` of `X`; the affine fields do not depend on that choice. -/
  E_affine : ∀ X : Finset (Link (Torus L)), 10 * sdiam X ≤ (L : ℕ) → ∀ e₀ ∈ X,
    ∀ A A' : X → Lie N, IsAffineLift e₀ A → IsAffineLift e₀ A' →
      derivX (E X) X 1 2 ![A, A'] = 0
  /-- (iv) "The function $H-S$ is constant on the set of fields with $|U(p)|\le\tau$ for all~$p$"
  (sections/02-construction.tex:62). -/
  HS_const : ∃ k : ℝ, ∀ U, (∀ p, absSU (hol U p) ≤ τ) →
    H U - (α * W.onTorus U + ∑ X, E X U) = k
  /-- (e.largeone) "$H(U)-H(1)\ge S(U)-S(1)-C\alpha^2\,\#\{p:|U(p)|>\tau\}$" (sections/02-construction.tex:65). -/
  large_one : ∀ U, H U - H 1 ≥ (α * W.onTorus U + ∑ X, E X U) -
      (α * W.onTorus (L := L) 1 + ∑ X, E X 1) -
      C * α ^ 2 * ((Finset.univ.filter fun p => τ < absSU (hol U p)).card : ℝ)
  /-- (e.largetwo) "$H(U)-H(1)\ge c\,\alpha\sum_p\min\{|U(p)|^2,\tau|U(p)|\}-\alpha^{-c}\,|\Lambda|$"
  (sections/02-construction.tex:67); `|Λ|` is the number of points of the torus. -/
  large_two : ∀ U, H U - H 1 ≥
    c * α * ∑ p, min (absSU (hol U p) ^ 2) (τ * absSU (hol U p)) -
      α ^ (-c) * (Fintype.card (Pt (Torus L)) : ℝ)

/-- `H` is an admissible energy with coefficient `α`, with the constants `c`, `C`, `C_j`
(sections/02-construction.tex:42). -/
def IsAdmissible (c C : ℝ) (Cj : ℕ → ℝ) {L : ℕ+} (α : ℝ) (H : Field (Torus L) (SU N) → ℝ) :
    Prop :=
  Nonempty (AdmissibleData N c C Cj L α H)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Measure.lean` -/

section

section

noncomputable section

open MeasureTheory

namespace YMFlowChallenge

variable {N : ℕ}

/-- The product of the Haar probability measures over the links of the torus of side `L`
(sections/01-results.tex:9, "$\prod_e\dd U_e$"). -/
def haarField (L : ℕ+) : Measure (Field (Torus L) (SU N)) :=
  Measure.pi fun _ => haarSU N

/-- `H` is the energy of the law `μ`: `H` is continuous and `μ` has the density `exp(-H)` with
respect to the product of Haar measures (sections/02-construction.tex:38). The normalising constant is part
of `H`. -/
def IsEnergy {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) (H : Field (Torus L) (SU N) → ℝ) :
    Prop :=
  Continuous H ∧ μ = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (-H U))

/-- Wilson's action `∑_p ρ(U(p))`, every plaquette once (sections/01-results.tex:7). -/
def wilsonAction {L : ℕ+} (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), rho (hol U p)

/-- Wilson's law (e.wilson) with coupling `β` on the torus of side `L` (sections/01-results.tex:5-9): the
Haar product tilted by `-β ∑_p ρ(U(p))`, i.e. with density
`exp(-β ∑_p ρ(U(p))) / ∫ exp(-β ∑_p ρ)`. The integral is positive and finite for every real `β`
(`integrable_wilsonWeight` below), so Mathlib's convention for a non-integrable density is not used. -/
def wilsonLaw (L : ℕ+) (β : ℝ) : Measure (Field (Torus L) (SU N)) :=
  (haarField L).tilted fun U => -(β * wilsonAction U)

/-- Wilson's energy, normalised: `β ∑_p ρ(U(p)) + log ∫ exp(-β ∑_p ρ)`, the energy of `wilsonLaw L β`
(sections/02-construction.tex:38, "For Wilson's law it is $\beta\sum_p\rho(U(p))$ up to a constant"). The
integral is positive; that this is the energy of `wilsonLaw L β` is proved in `lean/tests/Tests.lean`
(`isEnergy_wilsonEnergy`). -/
def wilsonEnergy (L : ℕ+) (β : ℝ) (U : Field (Torus L) (SU N)) : ℝ :=
  β * wilsonAction U +
    Real.log (∫ V : Field (Torus L) (SU N), Real.exp (-(β * wilsonAction V)) ∂haarField L)

/-- `haarSU N` is a probability measure. -/
theorem isProbabilityMeasure_haarSU (N : ℕ) : IsProbabilityMeasure (haarSU N) := by
  refine ⟨?_⟩
  have h := Measure.haarMeasure_self (G := SU N)
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SU N)))
  simpa [haarSU] using h

/-- The product of the Haar measures is a probability measure. -/
theorem isProbabilityMeasure_haarField (N : ℕ) (L : ℕ+) :
    IsProbabilityMeasure (haarField (N := N) L) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold haarField
  infer_instance

/-- `ρ` is continuous on `SU(N)`. -/
theorem continuous_rho (N : ℕ) : Continuous (rho : SU N → ℝ) := by
  unfold rho
  exact continuous_const.sub
    ((Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)).div_const _)

/-- Wilson's action is a continuous function of the field on a torus. -/
theorem continuous_wilsonAction (N : ℕ) (L : ℕ+) :
    Continuous (wilsonAction : Field (Torus L) (SU N) → ℝ) := by
  unfold wilsonAction hol
  refine continuous_finsetSum _ fun p _ => (continuous_rho N).comp ?_
  fun_prop

/-- The weight `exp(-β ∑_p ρ(U(p)))` is integrable for the product of Haar measures. -/
theorem integrable_wilsonWeight (N : ℕ) (L : ℕ+) (β : ℝ) :
    Integrable (fun U : Field (Torus L) (SU N) => Real.exp (-(β * wilsonAction U)))
      (haarField L) := by
  haveI := isProbabilityMeasure_haarField N L
  exact (Real.continuous_exp.comp (continuous_neg.comp
    (continuous_const.mul (continuous_wilsonAction N L)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Wilson's law is a probability measure, for every real `β` (the weight is integrable, so
Mathlib's convention for a non-integrable tilt is not used). -/
theorem isProbabilityMeasure_wilsonLaw (N : ℕ) (L : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (wilsonLaw (N := N) L β) := by
  haveI := isProbabilityMeasure_haarField N L
  exact isProbabilityMeasure_tilted (integrable_wilsonWeight N L β)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/BlockAverage.lean` -/

section

section

noncomputable section

open MeasureTheory

namespace YMFlowChallenge

variable {N : ℕ}

/-- The indices of the random choices: the points and the links of the coarse torus
(sections/02-construction.tex:14). -/
abbrev Site (Lc : ℕ+) := Pt (Torus Lc) ⊕ Link (Torus Lc)

/-- The position of an index: the point itself, or the base point of the link; used for the distance in
(i) (sections/02-construction.tex:20, "the variables~$\omega_z$ within distance $R_0b$ of the link~$e$"). -/
def Site.base {Lc : ℕ+} : Site Lc → Pt (Torus Lc)
  | .inl y => y
  | .inr l => l.1

/-- The random choices `ω = (ω_z)`, with values in `[0,1]` (sections/02-construction.tex:14). -/
abbrev Ω (Lc : ℕ+) := Site Lc → unitInterval

/-- The law of the random choices: independent and uniform on `[0,1]` (sections/02-construction.tex:14). -/
def omegaLaw (Lc : ℕ+) : Measure (Ω Lc) := Measure.pi fun _ => volume

/-- The law of one noise variable `ζ_e`: density proportional to `exp(-γ ρ(ζ))` with respect to Haar
measure (sections/02-construction.tex:14). The normaliser lies in `(0, ∞)` for every real `γ`
(`isProbabilityMeasure_noiseLaw` in `lean/tests/Tests.lean`); the flow uses `γ = β_m > 0`. -/
def noiseLaw (N : ℕ) (γ : ℝ) : Measure (SU N) :=
  let w : SU N → ENNReal := fun V => ENNReal.ofReal (Real.exp (-γ * rho V))
  ((∫⁻ V, w V ∂haarSU N)⁻¹) • (haarSU N).withDensity w

/-- The law of the noise field `ζ`, independent over the coarse links (sections/02-construction.tex:14). -/
def noiseField (N : ℕ) (Lc : ℕ+) (γ : ℝ) : Measure (Field (Torus Lc) (SU N)) :=
  Measure.pi fun _ => noiseLaw N γ

/-- The law of the block average with parameter `γ` of a random field with law `μ` on the torus of
side `Lf = b Lc`, for given measurable functions `Q` (sections/02-construction.tex:10-18): the image of
`μ ⊗ noise ⊗ choices` under `(U, ζ, ω) ↦ (ζ_e Q_e(U, ω))_e`. The proof `_hQ` that `Q` is jointly
measurable is an argument, so that the law is formed only for measurable `Q`; then the map is
measurable and the image is a genuine image measure (`isProbabilityMeasure_blockLaw` in
`lean/tests/Tests.lean`), not Mathlib's value `0` for a map which is not almost everywhere
measurable. -/
def blockLaw {b : ℕ} {Lc Lf : ℕ+} (_h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (_hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) : Measure (Field (Torus Lc) (SU N)) :=
  (μ.prod ((noiseField N Lc γ).prod (omegaLaw Lc))).map
    fun p => fun e => p.2.1 e * Q p.1 p.2.2 e

/-- The cube `{-(b-1)/2, …, (b-1)/2}⁴` of points of `ℤ⁴` (sections/02-construction.tex:30), with
integer division. It is used only for the block factor of a construction, an odd `b ≥ 3`, where it
has `b⁴` points; the formula is defined for every natural number `b`. -/
def centredCube (b : ℕ) : Finset (Pt ℤ) :=
  Fintype.piFinset fun _ : Dir => Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2)

/-- The linear map `T` of part (iv) of Axiom a.average: `(T A)_(y,i) = ∑_z w(z) ∑_{j<b} A_(by+z+je_i, i)`
(sections/02-construction.tex:28), with `w` the law of the sum of `r` independent uniform points
`c_1, …, c_r` of the cube (sections/02-construction.tex:30), written as the average over
`(c_1, …, c_r)`. It is used only for the block factor `b` (odd, `b ≥ 3`) and the number `r ≥ 4` of a
construction; the formula is defined for all natural numbers `b`, `r`. -/
def Tmap (b r : ℕ) (A : Field ℤ (Lie N)) (e : Link ℤ) : Lie N :=
  ((centredCube b).card : ℝ)⁻¹ ^ r •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ j ∈ Finset.range b,
      A (coarseZ b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2)

/-- The correction `ψ_A(y) = ∑_f ψ(f) A_{f + by}`, the sum over the links `f` within distance `R₀ b` of
the origin: a linear function of the variables of `A` within distance `R₀ b` of `by`
(sections/02-construction.tex:26), given by one real kernel `ψ` for all `y` and acting in the same
way on each component. It is used only with the parameters of a construction. -/
def psiMap (b R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ (Lie N)) (y : Pt ℤ) : Lie N :=
  ∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b y, f.2)

/-- The derivative of the block average at the flat field, `A ↦ T A + ∇ψ_A`:
`(T A + ∇ψ_A)_(y,i) = (T A)_(y,i) + ψ_A(y + e_i) - ψ_A(y)` (sections/02-construction.tex:26). It is
used only with the parameters of a construction (odd `b ≥ 3`, `r ≥ 4`); the formula is defined for
all natural numbers `b`, `r`, `R₀`. -/
def Tbar (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) : Lie N :=
  Tmap b r A e + (psiMap b R₀ ψ A e.tgt - psiMap b R₀ ψ A e.1)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Flow.lean` -/

section

section

noncomputable section

open MeasureTheory

namespace YMFlowChallenge

variable {N : ℕ}

/-- The constant `κ = 11 N² / (12 π²)` (sections/01-results.tex:41, sections/02-construction.tex:81). -/
def kappa (N : ℕ) : ℝ := 11 * (N : ℝ) ^ 2 / (12 * Real.pi ^ 2)

/-- The number `h_m = β_* + κ (n - m) log b` (sections/02-construction.tex:83), for `0 ≤ m ≤ n`. -/
def hseq (N b : ℕ) (βstar : ℝ) (n m : ℕ) : ℝ :=
  βstar + kappa N * ((n : ℝ) - m) * Real.log b

/-- The side `b^{n-m} L'` of the torus of `U_m` (sections/01-results.tex:34, "The field $U_m$ lives on a torus
of side $L/\ell_m$"), with `L = bⁿ L'`. -/
def sideAt (b : ℕ) (hb : 0 < b) (n : ℕ) (L' : ℕ+) (m : ℕ) : ℕ+ :=
  ⟨b ^ (n - m) * L', Nat.mul_pos (Nat.pow_pos hb) L'.pos⟩

/-- `side m = b · side (m+1)` for `m < n`. -/
theorem sideAt_succ (b : ℕ) (hb : 0 < b) {n m : ℕ} (L' : ℕ+) (h : m < n) :
    ((sideAt b hb n L' m : ℕ+) : ℕ) = b * sideAt b hb n L' (m + 1) := by
  simp only [sideAt, PNat.mk_coe]
  have : n - m = (n - (m + 1)) + 1 := by omega
  rw [this, pow_succ]
  ring

/-- The field `U_m` of the sequence is defined: `m ≤ n` and `h_k/2 ≤ β_k ≤ 2h_k` for every `k < m`
(sections/02-construction.tex:86). There is no condition on `β_m` itself. -/
def Defined (N b : ℕ) (βstar : ℝ) (n : ℕ) (βs : ℕ → ℝ) (m : ℕ) : Prop :=
  m ≤ n ∧ ∀ k < m, hseq N b βstar n k / 2 ≤ βs k ∧ βs k ≤ 2 * hseq N b βstar n k

/-- If `U_{m+1}` is defined, then `m < n`. -/
theorem Defined.lt {b : ℕ} {βstar : ℝ} {n : ℕ} {βs : ℕ → ℝ} {m : ℕ}
    (h : Defined N b βstar n βs (m + 1)) : m < n := h.1

/-- If `U_{m+1}` is defined, then `U_m` is defined. -/
theorem Defined.prev {b : ℕ} {βstar : ℝ} {n : ℕ} {βs : ℕ → ℝ} {m : ℕ}
    (h : Defined N b βstar n βs (m + 1)) : Defined N b βstar n βs m :=
  ⟨by have := h.1; omega, fun k hk => h.2 k (by omega)⟩

/-- The type of the functions `Q_e` of Axiom a.average, all coarse links at once: for a fine torus of
side `Lf = b Lc`, a fine field and the random choices, a coarse field (sections/02-construction.tex:18). -/
abbrev QFun (N b : ℕ) : Type :=
  ∀ {Lc Lf : ℕ+}, (Lf : ℕ) = b * Lc → Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N)

/-- The law `μ_m` of `U_m`, defined only when `U_m` is defined: Wilson's law with `β_0` on the torus
of side `bⁿ L'`; for `m + 1`, the law of the block average of `U_m` with parameter `β_m`
(sections/02-construction.tex:86). It takes the proof `hQ` that the functions `Q` are measurable, which the
block law requires. -/
def flowLaw (b : ℕ) (hb : 0 < b) (βstar : ℝ) (Q : QFun N b)
    (hQ : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
      Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2)
    (n : ℕ) (L' : ℕ+) (βs : ℕ → ℝ) :
    (m : ℕ) → Defined N b βstar n βs m → Measure (Field (Torus (sideAt b hb n L' m)) (SU N))
  | 0, _ => wilsonLaw _ (βs 0)
  | m + 1, h =>
      blockLaw (sideAt_succ b hb L' h.lt) (Q (sideAt_succ b hb L' h.lt)) (hQ _) (βs m)
        (flowLaw b hb βstar Q hQ n L' βs m h.prev)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Construction.lean` -/

section

section

noncomputable section

open MeasureTheory

namespace YMFlowChallenge

/-- The facts taken from the construction of four-dimensional Yang–Mills theory, for the gauge group
`SU(N)` and the drift tolerance `ε`: the constants and the functions `Q` of the block average, with the
properties of Axiom a.average; the constants of Definition d.admissible; Wilson's energy is admissible;
and Axiom a.step (sections/02-construction.tex:16-32, 70-73, 79-95). -/
structure Construction (N : ℕ) (ε : ℝ) where
  /-- "For $N\ge2$" (sections/01-results.tex:4). -/
  two_le_N : 2 ≤ N
  /-- The tolerance `ε` in place of `1/4` in (e.rough), `0 < ε ≤ 1/4`. -/
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 4

  /- ### Axiom a.average (sections/02-construction.tex:16-32) -/

  /-- "There are an odd integer $b\ge3$, a number~$R_0$, and measurable functions $Q_e$ with values
  in~$\SU$, all depending only on~$N$, such that the following holds on every torus whose side is a
  multiple of~$b$" (sections/02-construction.tex:18). -/
  b : ℕ
  b_odd : Odd b
  three_le_b : 3 ≤ b
  /-- The radius `R₀` (sections/02-construction.tex:18); a natural number suffices for lattice distances. -/
  R₀ : ℕ
  /-- "an integer $r\ge4$ which depends only on~$N$" (sections/02-construction.tex:30). -/
  r : ℕ
  four_le_r : 4 ≤ r
  /-- The functions `Q_e(U, ω)`, all coarse links at once, on every pair of tori of sides
  `Lf = b Lc` (sections/02-construction.tex:18). -/
  Q : QFun N b
  /-- "measurable functions $Q_e$" (sections/02-construction.tex:18). -/
  Q_meas : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
    Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2
  /-- (i) "The value $Q_e(U,\omega)$ depends only on the links of $U$ and on the variables~$\omega_z$
  within distance $R_0b$ of the link~$e$" (sections/02-construction.tex:20). Distances in the fine torus; the
  coarse point or link `z` sits at `b z`. -/
  Q_local : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (e : Link (Torus Lc))
    (U U' : Field (Torus Lf) (SU N)) (ω ω' : Ω Lc),
    (∀ f, ldist f (coarsePos h e) ≤ R₀ * b → U f = U' f) →
    (∀ z : Site Lc, pdist (coarsePt h z.base) (coarsePt h e.1) ≤ R₀ * b → ω z = ω' z) →
    Q h U ω e = Q h U' ω' e
  /-- (ii) "Suppose that $U$ is changed by a gauge transformation~$g$ ... Then the law of the field
  $Q(U,\omega)$ is changed by the gauge transformation $y\mapsto g(by)$" (sections/02-construction.tex:22). -/
  Q_gauge : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (g : Gauge (Torus Lf) N)
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h (gaugeAct g U) ω) =
      (omegaLaw Lc).map (fun ω => gaugeAct (fun y => g (coarsePt h y)) (Q h U ω))
  /-- (ii) "or by a translation, a reflection or a permutation of the coordinates which maps the
  points of the coarse torus to themselves. Then the law of the field $Q(U,\omega)$ is changed ... by
  the same symmetry" (sections/02-construction.tex:22). These symmetries are the lifts of the symmetries of
  the coarse torus. -/
  Q_sym : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (Θ : Sym (Torus Lc))
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h ((Θ.lift h).pull U) ω) =
      (omegaLaw Lc).map (fun ω => Θ.pull (Q h U ω))
  /-- (iii) "There is $\delta_0>0$, depending only on~$N$" (sections/02-construction.tex:24). -/
  δ₀ : ℝ
  δ₀_pos : 0 < δ₀
  /-- (iii) "This function is the same for all tori: it is the translate of one function of the
  fields on~$\Z^4$" (sections/02-construction.tex:24): one function `q i` for each direction `i`, the value at
  the link `(0,i)`. -/
  q : Dir → Field ℤ (SU N) → SU N
  /-- `q i` depends only on the links within distance `R₀ b` of `(0,i)` (sections/02-construction.tex:20). -/
  q_local : ∀ i, DependsOn (q i) {f | ldist f ((0 : Pt ℤ), i) ≤ R₀ * b}
  /-- (iii) "on the set of fields with $|U(p)|\le\delta_0$ for every plaquette $p$ within distance
  $R_0b$ of~$e$, the value $Q_e(U,\omega)$ does not depend on~$\omega$. ... it is the translate of one
  function of the fields on~$\Z^4$, evaluated at the periodic extension of~$U$"
  (sections/02-construction.tex:24). The translate by `b y` of the periodic extension is read at `(0,i)`. -/
  Q_flat : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (ω : Ω Lc)
    (e : Link (Torus Lc)),
    (∀ p ∈ plaqNear (coarsePos h e) (R₀ * b), absSU (hol U p) ≤ δ₀) →
    Q h U ω e = q e.2 (translate (coarseZ b (liftPt e.1)) (periodic Lf U))
  /-- (iii) "It is a real analytic function of~$U$ there" (sections/02-construction.tex:24), weakened to
  infinitely differentiable: on the open set of fields with `|U(p)| < δ₁` for the plaquettes
  within distance `R₀ b` of `(0,i)`, for some `δ₁ > δ₀`, `q i` is `C^∞` in the exponential chart
  `a ↦ q i (exp(a) U)` at every point, in the matrix entries. -/
  q_smooth : ∃ δ₁ : ℝ, δ₀ < δ₁ ∧ ∀ (i : Dir) (U : Field ℤ (SU N)),
    (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) < δ₁) →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (q i) (ballLinks (R₀ * b)) U) 0
  /-- (iii) "each of its derivatives is bounded by a constant which depends only on $N$ and the
  order" (sections/02-construction.tex:24). -/
  Cq : ℕ → ℝ
  q_bound : ∀ (i : Dir) (U : Field ℤ (SU N)),
    (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) ≤ δ₀) →
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (chartSU (q i) (ballLinks (R₀ * b)) U) 0‖ ≤ Cq k
  /-- (iv) "At the flat field, $Q_e(1,\omega)=1$" (sections/02-construction.tex:26). -/
  Q_one : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (ω : Ω Lc), Q h 1 ω = 1
  /-- (iv) "$\psi(y)$ is a linear function of the variables of~$A$ within distance $R_0b$ of~$by$"
  (sections/02-construction.tex:26): one real kernel, `ψ_A(y) = ∑_f ψ(f) A_{f+by}` (`psiMap`). -/
  ψ : Link ℤ → ℝ
  /-- (iv) "For a field $A$ with values in the Lie algebra, the derivative of $Q_e(\exp(tA),\omega)$
  at $t=0$ is $(TA+\nabla\psi)_e$" (sections/02-construction.tex:26), on `ℤ⁴` at the link `(0,i)`, in the
  matrix entries. -/
  q_deriv : ∀ (i : Dir) (A : Field ℤ (Lie N)),
    HasDerivAt (fun t : ℝ => fun s u : Fin N =>
        ((q i (expField (t • A)) : Matrix (Fin N) (Fin N) ℂ) s u))
      (fun s u => (Tbar b r R₀ ψ A ((0 : Pt ℤ), i)).mat s u) 0
  /-- (iv) "If $A=\nabla\phi$, the derivative is the gradient of the function $y\mapsto\phi(by)$"
  (sections/02-construction.tex:30). -/
  Tbar_grad : ∀ φ : Pt ℤ → Lie N, Tbar b r R₀ ψ (grad φ) = grad fun y => φ (coarseZ b y)

  /- ### Axiom a.step (sections/02-construction.tex:79-95) -/

  /-- "let $\beta_*\ge3$ and $L_0\in4\mathbb N$ be numbers which depend only on~$N$"
  (sections/02-construction.tex:81). -/
  βstar : ℝ
  three_le_βstar : 3 ≤ βstar
  L₀ : ℕ
  L₀_pos : 0 < L₀
  four_dvd_L₀ : 4 ∣ L₀
  /-- "Here $c$, $C$ and $C_j$ are positive constants which depend only on~$N$. They are fixed such
  that Axiom~\ref{a.step} below holds" (sections/02-construction.tex:70). -/
  c : ℝ
  C : ℝ
  Cj : ℕ → ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  Cj_pos : ∀ j, 0 < Cj j
  /-- "Wilson's energy $\beta\sum_p\rho(U(p))$ is admissible with coefficient~$\beta$, with $E=0$ and
  $S=H$" (sections/02-construction.tex:73), with the constants above, on every torus and for every
  `β ≥ 3`: there are admissible data with every `E_X = 0` whose function `W` has the value
  `∑_p ρ(U(p))` on that torus, so that `S = β ∑_p ρ(U(p))` is the energy up to the normalising
  constant. Only this value on the torus is fixed: the family `a_X` of the data is not required to be
  the six plaquette terms at the origin, and it may change with the side and with `β`. -/
  wilson : ∀ (L : ℕ+) (β : ℝ), 3 ≤ β →
    ∃ d : AdmissibleData N c C Cj L β (wilsonEnergy L β),
      (∀ X, d.E X = 0) ∧ ∀ U : Field (Torus L) (SU N), d.W.onTorus U = wilsonAction U
  /-- "for all $n$, $L$ and $\beta$ as above the numbers $\beta_1,\beta_2,\ldots$ can be chosen one
  after the other with the following property. If $U_{m+1}$ is defined, then its energy is
  admissible with the coefficient~$\beta_{m+1}$, and
  $|\beta_{m+1}-\beta_m+\kappa\log b|\le\frac14\,\kappa\log b$" (sections/02-construction.tex:90-93), with
  `ε` for `1/4`. The side is `L = bⁿ L'` with `L₀ ∣ L'`. The property at step `m+1` involves only
  `β_0, …, β_{m+1}`, so a whole sequence chosen at once is the same as a choice one after the
  other. -/
  step : ∀ (n : ℕ), 1 ≤ n → ∀ (L' : ℕ+), L₀ ∣ (L' : ℕ) → ∀ β : ℝ,
    hseq N b βstar n 0 / 2 ≤ β → β ≤ 2 * hseq N b βstar n 0 →
    ∃ βs : ℕ → ℝ, βs 0 = β ∧ ∀ (m : ℕ) (hm : Defined N b βstar n βs (m + 1)),
      (∃ H, IsEnergy (flowLaw b (by omega) βstar Q Q_meas n L' βs (m + 1) hm) H ∧
        IsAdmissible c C Cj (βs (m + 1)) H) ∧
      |βs (m + 1) - βs m + kappa N * Real.log b| ≤ ε * kappa N * Real.log b

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Correlation.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

open MeasureTheory Filter Topology

open scoped ENNReal

variable {N : ℕ}

/-- The periodic extension of fields on the torus of side `L` to fields on `ℤ⁴` is measurable. -/
theorem measurable_periodic (L : ℕ+) :
    Measurable fun U : Field (Torus L) (SU N) => periodic L U :=
  measurable_pi_lambda _ fun e => measurable_pi_apply (projLink L e)

/-- The image of Wilson's law at `β` on the torus of side `L` under the periodic extension, a
probability measure on the fields of `ℤ⁴` (sections/01-results.tex:20, "a weak limit of the laws
(e.wilson)"; the periodic extension as in sections/02-construction.tex:48). -/
def periodicWilson (N : ℕ) (β : ℝ) (L : ℕ+) : ProbabilityMeasure (Field ℤ (SU N)) :=
  ⟨(wilsonLaw L β).map fun U => periodic L U, by
    haveI := isProbabilityMeasure_wilsonLaw N L β
    exact Measure.isProbabilityMeasure_map (measurable_periodic L).aemeasurable⟩

/-- `μ` is an infinite-volume limit of Wilson's laws at `β` along tori whose sides are multiples of
`L₂` (sections/01-results.tex:20): along some sequence of such sides tending to infinity, the images of
Wilson's laws under the periodic extension converge to `μ` in the topology of `ProbabilityMeasure`
(weak convergence). -/
def IsInfiniteVolumeLimit (N : ℕ) (β : ℝ) (L₂ : ℕ+) (μ : ProbabilityMeasure (Field ℤ (SU N))) :
    Prop :=
  ∃ L : ℕ → ℕ+, (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) ∧ Tendsto (fun k => (L k : ℕ)) atTop atTop ∧
    Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)

/-- The continuous part of the paper's `𝒜₊` (sections/05-proofs.tex:143): continuous gauge invariant real
functions of finitely many links whose endpoints satisfy `x₄ ≥ 0`. For the link `(x, i)` this is
`0 ≤ x₄`, because the other endpoint `x + e_i` has the same or a larger fourth coordinate. The
paper's `x₄` is the coordinate `3`. -/
def positiveAlgebra (N : ℕ) : Set (Field ℤ (SU N) → ℝ) :=
  {Ψ | Continuous Ψ ∧ GaugeInv Ψ ∧
    ∃ Y : Finset (Link ℤ), (∀ e ∈ Y, 0 ≤ e.1 3) ∧ DependsOn Ψ ↑Y}

/-- The reflection form `⟨Ψ, Ψ⟩_Θ = E_μ[(ΘΨ) Ψ]` (sections/05-proofs.tex:147), with `(ΘΨ)(U) = Ψ(U^Θ)`
and `U^Θ` the field reflected by `x₄ ↦ -x₄` (`reflect4.pull`, sections/07-large.tex:8). It is used
only on continuous functions (the elements of `positiveAlgebra N`); a continuous function of the field
is bounded, the space of fields being compact, so the integrand is integrable. For other functions
the formula is defined but the integral may take Mathlib's value `0` of a non-integrable function. -/
def reflectionForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ U ∂(μ : Measure (Field ℤ (SU N)))

/-- The transfer form `⟨Ψ, TΨ⟩_Θ = E_μ[(ΘΨ) θ_{e₄}Ψ]` (sections/05-proofs.tex:145), `T` the transfer
operator; `θ_{e₄}Ψ` reads the links `e + e₄` (sections/05-proofs.tex:99), which is
`Ψ ∘ translate (unit 3)`. It is used only on continuous functions (the elements of
`positiveAlgebra N`), where the integrand is bounded and continuous, hence integrable. -/
def transferForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ (translate (unit 3) U) ∂(μ : Measure (Field ℤ (SU N)))

/-- The statement `ξ(μ) ≥ X`. For `X ≤ 0` it holds. For `X > 0` it says: the supremum of
`E[(ΘΨ) θ_{e₄}Ψ] / E[(ΘΨ) Ψ]` over `Ψ ∈ positiveAlgebra N` with mean zero and positive denominator
is at least `exp(-1/X)`; every `a < exp(-1/X)` is beaten by some such `Ψ`. If there is no such `Ψ`
the statement fails for every `X > 0` (`ξ = 0`); if the supremum is at least `1` it holds for every
`X` (`ξ = ∞`). The only division is by `X > 0`; the quotients are written as products with the
positive denominator, and no logarithm occurs (sections/01-results.tex:20;
sections/05-proofs.tex:147-153). -/
def CorrelationLengthAtLeast (μ : ProbabilityMeasure (Field ℤ (SU N))) (X : ℝ) : Prop :=
  0 < X → ∀ a : ℝ, a < Real.exp (-1 / X) → ∃ Ψ ∈ positiveAlgebra N,
    ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧ 0 < reflectionForm μ Ψ ∧
      a * reflectionForm μ Ψ < transferForm μ Ψ

/-- The correlation length `ξ(μ) ∈ [0, ∞]`: the supremum of the `X > 0` with `ξ(μ) ≥ X`, and `0` if
there is none. It is `∞` exactly when the supremum of the quotients is at least `1`. For the
infinite-volume limits of Wilson's laws along even sides at `β ≥ 0` this is the number of
sections/01-results.tex:20 defined by the spectrum of the transfer operator, by the argument in the
header of this file; the library proves this in the theorem `XiSpectral`. -/
def correlationLength (μ : ProbabilityMeasure (Field ℤ (SU N))) : ℝ≥0∞ :=
  ⨆ (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X), ENNReal.ofReal X

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Scales.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

/-- The exponent `12π²β/(11N²) = β/κ` of (e.Re), with `κ = 11N²/(12π²)` (sections/01-results.tex:16, 41). -/
def oneLoopExponent (N : ℕ) (β : ℝ) : ℝ := 12 * Real.pi ^ 2 * β / (11 * (N : ℝ) ^ 2)

/-- The exit radius `R_e = δ β^{-51/121} exp(12π²β/(11N²))` (sections/01-results.tex:16, "R_e\coloneqq\delta\,
\beta^{-\nf{51}{121}}\exp\Big(\frac{12\pi^2}{11N^2}\,\beta\Big)"). Used only for `δ > 0` and
`β ≥ β̄ > 0`. -/
def exitRadius (N : ℕ) (δ β : ℝ) : ℝ :=
  δ * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)

/-- The side unit `L₀ b^j b^M` of a construction along whose multiples Theorem A takes its limits
(sections/04-energy.tex:224, "let $L_1\coloneqq L_0b^j$"; sections/01-results.tex:45, "a multiple
of~$L_1\ell_M$", `ℓ_M = b^M`). -/
def Construction.sideA {N : ℕ} {ε : ℝ} (K : Construction N ε) (j M : ℕ) : ℕ+ :=
  ⟨K.L₀ * K.b ^ j * K.b ^ M,
    Nat.mul_pos (Nat.mul_pos K.L₀_pos (Nat.pow_pos (by have := K.three_le_b; omega)))
      (Nat.pow_pos (by have := K.three_le_b; omega))⟩

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Forms.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ}

/-- The diameter of the links `e_1, …, e_l`: the largest distance `|e_s - e_t|` (note, Definition 2.7,
"where the diameter is the largest distance $|e_s-e_t|$"); `0` for `l ≤ 1`. -/
def tupleDiam {R : Type} [CommRing R] [CoordAbs R] {l : ℕ} (es : Fin l → Link R) : ℕ :=
  Finset.univ.sup fun st : Fin l × Fin l => ldist (es st.1) (es st.2)

/-- A form of degree `l` on the fields of `ℤ⁴` with values in the Lie algebra, given by its
coefficients: for links `e_1, …, e_l` the multilinear function `F(e_1,…,e_l)` of `l` elements of the
Lie algebra (note, Definition 2.7). Continuity is automatic in finite dimension; it gives the
operator norm `‖F es‖`, which is the note's `|F(e_1,…,e_l)|`. -/
abbrev Form (N l : ℕ) : Type :=
  (Fin l → Link ℤ) → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ

/-- The norm (e.formnorm) of a form (note, Definition 2.7):
`‖F‖_ν = sup_e max_i Σ_{e_1,…,e_l : e_i = e} exp(ν diam{e_1,…,e_l}) |F(e_1,…,e_l)|`, in `ℝ≥0∞`.
For `l = 0` the maximum over the empty set of indices is `0`. -/
def Form.wnorm {l : ℕ} (ν : ℝ) (F : Form N l) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, ⨆ i : Fin l, ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)

/-- The norm (e.formnorm) of a kernel `K(e,e')` which acts in the same way on each component (note,
Definition 2.7: "for an operator which acts in the same way on each component … it is the absolute
value of its real coefficient"), for `l = 2`:
`sup_e max(Σ_{e'} e^{ν|e-e'|} |K(e,e')|, Σ_{e'} e^{ν|e'-e|} |K(e',e)|)`, in `ℝ≥0∞`. Used in (e.class). -/
def Kern.wnorm (ν : ℝ) (K : Kern) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))

/-- The kernel is symmetric. -/
def Kern.IsSymm (K : Kern) : Prop := ∀ e e', K e e' = K e' e

/-- The kernel is invariant under the translations of `ℤ⁴`. -/
def Kern.TransInv (K : Kern) : Prop := ∀ (v : Pt ℤ) (e e' : Link ℤ), K (e.1 + v, e.2) (e'.1 + v, e'.2) = K e e'

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/GaussStep.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

/-- The action `(K B)_e = Σ_f K(e,f) B_f` of a real kernel on a field with values in a real vector
space (the same on each component). A `tsum`: it converges absolutely when the rows of `K` are
summable and `B` is bounded, or when `B` has finite support, which is the case at every use. -/
def Kern.act {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] (K : Kern)
    (B : Field ℤ M) : Field ℤ M :=
  fun e => ∑' f, K e f • B f

/-- A real field is square summable. -/
def Memℓ2 (A : Field ℤ ℝ) : Prop := Summable fun e => A e ^ 2

/-- `⟨A, A'⟩ = Σ_e A_e A'_e`. -/
def l2inner (A A' : Field ℤ ℝ) : ℝ := ∑' e, A e * A' e

/-- `‖A‖² = Σ_e A_e²`. -/
def l2sq (A : Field ℤ ℝ) : ℝ := ∑' e, A e ^ 2

/-- The pairing `⟨A, K A'⟩`. For square summable fields and a kernel with summable rows and columns
it converges absolutely (Schur); for finitely supported fields it is the Core's finite sum
`Kern.quad` (`Kern.pair_eq_quad`). -/
def Kern.pair (K : Kern) (A A' : Field ℤ ℝ) : ℝ := l2inner A (K.act A')

/-- The data of Axiom a.average which enter the Gaussian objects: the block factor `b`, the number
`r` of the weight `w`, the radius `R₀` and the kernel `ψ` (note, Section 4: "the constants depend
only on `b`, `r`, `R₀`, `w`, `ψ`"). -/
structure BlockParams where
  /-- The block factor. -/
  b : ℕ
  /-- The number of independent uniform points in the weight `w`. -/
  r : ℕ
  /-- The radius of the block average. -/
  R₀ : ℕ
  /-- The kernel of `ψ_A`. -/
  ψ : Link ℤ → ℝ

/-- The block parameters of a construction. -/
def Construction.params {N : ℕ} {ε : ℝ} (K : Construction N ε) : BlockParams :=
  ⟨K.b, K.r, K.R₀, K.ψ⟩

/-- The tree `𝒯` (note, Definition 4.1: "the set of links of a spanning tree of the cell
`{0,…,b-1}⁴`, together with the translates of these links by the vectors of `bℤ⁴`"). The note leaves
the spanning tree free; we fix the axial tree of Definition 5.12, which is also the tree of the paths
`π_x` of Definition 6.6: with `r = x mod b`, the link `(x,i)` belongs to `𝒯` iff `r_i + 1 < b` (both
endpoints in the cell of `x`) and `r_l = 0` for every `l > i`. -/
def inTree (b : ℕ) (e : Link ℤ) : Prop :=
  e.1 e.2 % (b : ℤ) + 1 < b ∧ ∀ l : Dir, e.2 < l → e.1 l % (b : ℤ) = 0

instance (b : ℕ) : DecidablePred (inTree b) := fun e => by unfold inTree; infer_instance

/-- The square summable real fields which vanish on `𝒯` (the space `ℓ²_𝒯` of the note). -/
def FreeL2 (b : ℕ) (A : Field ℤ ℝ) : Prop := Memℓ2 A ∧ ∀ e, inTree b e → A e = 0

/-- The map `A ↦ T A + ∇ψ_A` on fields with values in any real vector space, with the formula of the
Core's `Tbar` (sections/02-construction.tex:26-30): `T` averages `A` over the `b` links
`by + z + j e_i`, `j < b`, with the weight `w` of `r` uniform points of the centred cube, and `ψ_A` is
the linear function `Σ_f ψ(f) A_{f+by}`. -/
def TbarM {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ M)
    (e : Link ℤ) : M :=
  (((centredCube b).card : ℝ)⁻¹ ^ r •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ j ∈ Finset.range b,
      A (coarseZ b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2)) +
  ((∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b e.tgt, f.2)) -
    ∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b e.1, f.2))

/-- `T̄` on real fields for the block parameters `p`. -/
def BlockParams.Tb (p : BlockParams) (A : Field ℤ ℝ) : Field ℤ ℝ := TbarM p.b p.r p.R₀ p.ψ A

/-- The expression in braces of (e.linearstep): `½⟨A,KA⟩ + ½‖B - T̄A‖²`. -/
def stepEnergy (p : BlockParams) (K : Kern) (B A : Field ℤ ℝ) : ℝ :=
  K.pair A A / 2 + l2sq (B - p.Tb A) / 2

/-- The infimum of (e.linearstep) over the square summable fields which vanish on `𝒯`
(note:612); it is `½⟨B, K'B⟩`. -/
def stepInf (p : BlockParams) (K : Kern) (B : Field ℤ ℝ) : ℝ :=
  ⨅ A : {A : Field ℤ ℝ // FreeL2 p.b A}, stepEnergy p K B A.1

/-- The unit field `1_e` (note:614). -/
def unitField (e : Link ℤ) : Field ℤ ℝ := Pi.single e 1

/-- The form `K'` of (e.linearstep), by polarisation of `B ↦ 2·stepInf(B) = ⟨B, K'B⟩`:
`K'(f,f') = stepInf(1_f + 1_f') - stepInf(1_f) - stepInf(1_f')` (note, Definition 4.1). -/
def Kern.prime (p : BlockParams) (K : Kern) : Kern := fun f f' =>
  stepInf p K (unitField f + unitField f') - stepInf p K (unitField f) - stepInf p K (unitField f')

/-- `K_0 = curl* curl` as a kernel: `K_0(e,e') = Σ_p curl(1_e)(p) curl(1_e')(p)`, the sum over the
plaquettes with a boundary link `e` (note, Definition 4.1; `Kern.quad curlKern A = curlSq A`,
`curlKern_quad`). -/
def curlKern : Kern := fun e e' =>
  ∑ q ∈ plaqAround {e}, curl (unitField e) q * curl (unitField e') q

/-- The forms `K_0 = curl*curl`, `K_{m+1} = (K_m)'` (note, Definition 4.1). -/
def Kseq (p : BlockParams) : ℕ → Kern
  | 0 => curlKern
  | m + 1 => (Kseq p m).prime p

/-- The class (e.class) of the note (Definition 4.1, note:637-641): `K` is a quadratic form, that is a
**symmetric** kernel, invariant under the translations, with `‖K‖_ν ≤ η⁻¹` and
`η‖curl A‖² ≤ ⟨A,KA⟩ ≤ η⁻¹‖curl A‖²` for all finitely supported `A`. Symmetry is part of the class:
the quadratic tests do not see a skew part, but `Γ = M⁻¹` and `J` do (counterexample to
4.9 with a translation invariant skew `S`). -/
def InClass (η ν : ℝ) (K : Kern) : Prop :=
  K.IsSymm ∧ K.TransInv ∧ K.wnorm ν ≤ ENNReal.ofReal η⁻¹ ∧
    ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A ∧ K.quad A ≤ η⁻¹ * curlSq A

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/FlowData.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

theorem Construction.b_pos (K : Construction N ε) : 0 < K.b := by
  have := K.three_le_b
  omega

/-- A flow `(n, L', β)` of the construction (note, Definition 1.4) together with the choices fixed once
for it: the sequence `(β_m)` of Axiom a.step with `β_0 = β`, for every level `m + 1` at which
`U_{m+1}` is defined an energy `H_{m+1}` of its law and an admissible decomposition with coefficient
`β_{m+1}`, and admissible data for Wilson's energy at the level `0` with `E = 0` and torus sum of `W`
equal to Wilson's action (Definition 1.4(c)). -/
structure Flow (K : Construction N ε) where
  /-- The number of steps. -/
  n : ℕ
  one_le_n : 1 ≤ n
  /-- `L = bⁿ L'`. -/
  L' : ℕ+
  dvd_L' : K.L₀ ∣ (L' : ℕ)
  /-- The coefficients `β_m`, with `β_0 = β`. -/
  βs : ℕ → ℝ
  lo : hseq N K.b K.βstar n 0 / 2 ≤ βs 0
  hi : βs 0 ≤ 2 * hseq N K.b K.βstar n 0
  /-- The energy `H_{m+1}` chosen for the level `m + 1`. -/
  H : ∀ m, Defined N K.b K.βstar n βs (m + 1) →
    Field (Torus (sideAt K.b K.b_pos n L' (m + 1))) (SU N) → ℝ
  energy : ∀ m (hm : Defined N K.b K.βstar n βs (m + 1)),
    IsEnergy (flowLaw K.b K.b_pos K.βstar K.Q K.Q_meas n L' βs (m + 1) hm) (H m hm)
  /-- The admissible decomposition chosen for the level `m + 1`. -/
  data : ∀ m (hm : Defined N K.b K.βstar n βs (m + 1)),
    AdmissibleData N K.c K.C K.Cj (sideAt K.b K.b_pos n L' (m + 1)) (βs (m + 1)) (H m hm)
  rough : ∀ m, Defined N K.b K.βstar n βs (m + 1) →
    |βs (m + 1) - βs m + kappa N * Real.log K.b| ≤ ε * kappa N * Real.log K.b
  /-- The data of Definition 1.4(c) for Wilson's energy at the level `0`. -/
  data0 : AdmissibleData N K.c K.C K.Cj (sideAt K.b K.b_pos n L' 0) (βs 0)
    (wilsonEnergy (sideAt K.b K.b_pos n L' 0) (βs 0))
  data0_E : ∀ X, data0.E X = 0
  data0_W : ∀ U : Field (Torus (sideAt K.b K.b_pos n L' 0)) (SU N), data0.W.onTorus U = wilsonAction U

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `U_m` is defined (note, Definition 1.4). -/
abbrev Def (m : ℕ) : Prop := Defined N K.b K.βstar F.n F.βs m

/-- The side `L/ℓ_m` of the torus `Λ_m`. -/
abbrev side (m : ℕ) : ℕ+ := sideAt K.b K.b_pos F.n F.L' m

/-- The law of `U_m`. -/
abbrev law (m : ℕ) (hm : F.Def m) : MeasureTheory.Measure (Field (Torus (F.side m)) (SU N)) :=
  flowLaw K.b K.b_pos K.βstar K.Q K.Q_meas F.n F.L' F.βs m hm

/-- The fine side is `b` times the coarse side when `U_{m+1}` is defined. -/
theorem side_succ {m : ℕ} (hm1 : F.Def (m + 1)) : (F.side m : ℕ) = K.b * F.side (m + 1) :=
  sideAt_succ K.b K.b_pos F.L' hm1.lt

end Flow

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Torus.lean` -/

section

section

noncomputable section

open scoped Matrix

namespace YMFlowChallenge

/-- The lift of a torus link to `ℤ⁴`: base point in `{0,…,L-1}⁴`, the direction kept. -/
def liftLink {L : ℕ+} (e : Link (Torus L)) : Link ℤ := (liftPt e.1, e.2)

/-- The periodic kernel `K^Λ(e, f) = Σ_{f' above f} K(e', f')` of a kernel of `ℤ⁴` (note,
Definition 6.2), with `e'` the lift of `e` in `{0,…,L₁-1}⁴`; the first argument lives on the torus of
side `L₁`, the second on the torus of side `L₂` (fine and coarse sides for `J`, `T̄`; equal sides for
`K`, `Γ`). The note uses it only for kernels invariant under the translations of the relevant period,
for which the choice of `e'` does not matter, and with summable rows, for which the `tsum` converges. -/
def perKern (L₁ L₂ : ℕ+) (K : Link ℤ → Link ℤ → ℝ) (e : Link (Torus L₁)) (f : Link (Torus L₂)) :
    ℝ :=
  ∑' f' : (projLink L₂ ⁻¹' {f}), K (liftLink e) f'

/-- The tree `𝒯` on a torus whose side is a multiple of `b`: the image of the tree of `ℤ⁴` (whose
residues modulo `b` are well defined there). -/
def inTreeT (b : ℕ) {L : ℕ+} (e : Link (Torus L)) : Prop := inTree b (liftLink e)

instance (b : ℕ) (L : ℕ+) : DecidablePred (inTreeT b (L := L)) := fun e => by
  unfold inTreeT; infer_instance

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Gauge.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {R : Type} [CommRing R]

/-- The product `U(p,i) U(p+e_i,i) ⋯ U(p+(k-1)e_i,i)` along `k` steps in the direction `+e_i`. -/
def segPos {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) : ℕ → G
  | 0 => 1
  | k + 1 => segPos U p i k * U (p + (k : R) • unit i, i)

/-- The product `U(p-e_i,i)⁻¹ U(p-2e_i,i)⁻¹ ⋯ U(p-k e_i,i)⁻¹` along `k` steps in the direction `-e_i`. -/
def segNeg {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) : ℕ → G
  | 0 => 1
  | k + 1 => segNeg U p i k * (U (p - ((k + 1 : ℕ) : R) • unit i, i))⁻¹

/-- The product along the straight path from `p` to `p + t e_i`, `t ∈ ℤ`. -/
def segProd {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) (t : ℤ) : G :=
  if 0 ≤ t then segPos U p i t.toNat else segNeg U p i (-t).toNat

/-- The point `o + Σ_{l<k} z_l e_l` reached after the first `k` coordinates. -/
def pathPt (o : Pt R) (z : Pt ℤ) (k : ℕ) : Pt R :=
  o + ∑ l : Dir, if (l : ℕ) < k then ((z l : ℤ) : R) • unit l else 0

/-- `U[o, o+z]`: the product of `U` along the path from `o` to `o + z` which changes the coordinates
`x_1, …, x_4` one after the other, in this order (note, Definition 5.12). -/
def pathProd {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) : G :=
  segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1) *
    segProd U (pathPt o z 2) 2 (z 2) * segProd U (pathPt o z 3) 3 (z 3)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/GaussPoly.lean` -/

section

section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlowChallenge

variable {N : ℕ}

/-- The index set of an orthonormal basis of the Lie algebra. -/
abbrev LieIdx (N : ℕ) : Type := Fin (Module.finrank ℝ (Lie N))

/-- The fixed orthonormal basis of the Lie algebra (Mathlib's standard one, as in the Core's
`scalarPart`). -/
def lieBasis (N : ℕ) : OrthonormalBasis (LieIdx N) ℝ (Lie N) := stdOrthonormalBasis ℝ (Lie N)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Joint.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

/-- The Borel σ-algebra of the Lie algebra `su(N)`. -/
instance : MeasurableSpace (Lie N) := borel (Lie N)

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The fine fields `U_m` of the level `m`. -/
abbrev Fine (m : ℕ) : Type := Field (Torus (F.side m)) (SU N)

/-- The coarse fields `U_{m+1}` of the step from the level `m`. -/
abbrev Coarse (m : ℕ) : Type := Field (Torus (F.side (m + 1))) (SU N)

/-- `Ξ(U,V) = ∫ e^{-ℓ(Q(U,ω),V)} P(dω)` with `ℓ(q,V) = β_m Σ_e ρ(V_e q_e⁻¹)` (note, Statement 6.7(b)). -/
def Xi (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) : ℝ :=
  ∫ ω, Real.exp (-(F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) U ω e)⁻¹)))
    ∂(omegaLaw (F.side (m + 1)))

end Flow

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Fourier.lean` -/

section

section

noncomputable section

open MeasureTheory Matrix

open scoped ComplexConjugate ComplexOrder

namespace YMFlowChallenge

/-- `k·x = Σ_a k_a x_a` for a real momentum `k` and a point `x` of `ℤ⁴`. -/
def kdot (k : Dir → ℝ) (x : Pt ℤ) : ℝ := ∑ a, k a * (x a : ℝ)

/-- The plane wave `e^{ik·x}`. -/
def ewave (k : Dir → ℝ) (x : Pt ℤ) : ℂ := Complex.exp ((kdot k x : ℂ) * Complex.I)

/-- The symbol `Ŷ(k)_{ii'} = Σ_z Y((0,i),(z,i')) e^{ik·z}` of a kernel (note, Definition 4.1, quoting
sections/06-linear.tex:19): the same formula as the Core's `LocalTerms.symbol`. A `tsum`; it converges
absolutely when the rows of `Y` are summable, which is the case for every form of the class (e.class). -/
def Kern.symbolK (Y : Kern) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => ∑' z : Pt ℤ,
    (Y (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))

/-- The orthogonal projection `P_h = h h* / (h* h)` onto the line of a vector `h ∈ ℂ⁴`; zero if
`h = 0` (then `(h* h)⁻¹ = 0`). -/
def projOf (h : Dir → ℂ) : Matrix Dir Dir ℂ := (star h ⬝ᵥ h)⁻¹ • vecMulVec h (star h)

/-- The orthogonal projection `1 - P_h` onto the complement of `h`. -/
def piOf (h : Dir → ℂ) : Matrix Dir Dir ℂ := 1 - projOf h

/-- `Π(k)`, the orthogonal projection onto the complement of `h(k)` (note, Definition 4.1, quoting
sections/06-linear.tex:21). For `k ∈ [-π,π]⁴`, `h(k) = 0` only at `k = 0`, where `Π(0) = 1`;
the note does not use `Π(0)`. -/
def piK (k : Dir → ℝ) : Matrix Dir Dir ℂ := piOf (hvec k)

/-- The transverse inverse of a matrix `Y` with respect to `h` (note, Definition 4.1, "Norms"):
`(Y + P_h)⁻¹ - P_h`. If `Y h = 0`, `h* Y = 0` and `Y` is invertible on the complement of `h`, it is
the matrix which vanishes on `h` and inverts `Y` on the complement (`transInvMat_mulVec_self`,
`transInvMat_mul`, `transInvMat_unique`). For `h = 0` it is `0` (the note puts `C_K(0) = 0`). -/
def transInvMat (Y : Matrix Dir Dir ℂ) (h : Dir → ℂ) : Matrix Dir Dir ℂ :=
  if h = 0 then 0 else (Y + projOf h)⁻¹ - projOf h

/-- The transverse inverse `C_K(k)` of a translation invariant form `K` (note, Definition 4.1,
"Norms", and sections/06-linear.tex:29). -/
def Kern.transInv (K : Kern) (k : Dir → ℝ) : Matrix Dir Dir ℂ := transInvMat (K.symbolK k) (hvec k)

/-- The Euclidean norm `|k|` of a real momentum (note, Definition 4.1, "Norms": "For real `k`, `|k|` is
the Euclidean norm"). Mathlib's `‖k‖` on `Dir → ℝ` is the largest coordinate, not this norm. -/
def kEuc (k : Dir → ℝ) : ℝ := Real.sqrt (∑ i, k i ^ 2)

/-- The cube `[-π,π]⁴` of momenta. -/
def kbox : Set (Dir → ℝ) := Set.Icc (fun _ => -Real.pi) fun _ => Real.pi

/-- The kernel `Y((x,i),(x',i')) = (2π)^{-4} ∫ e^{ik·(x-x')} Y(k)_{ii'} dk` of a symbol `Y` (note,
Definition 4.1, Realization (b)); `e^{ik·(x-x')}` is written `e^{ik·x} \overline{e^{ik·x'}}`. The note
proves that the integral is real for the symbols it uses; the definition takes the real part. -/
def covKernel (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) : Kern := fun e e' =>
  ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2).re

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Derivs.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The field `X` at the link `e` and `0` elsewhere. -/
def atLink {M : Type} [Zero M] (e : Link R) (X : M) : Field R M := Pi.single e X

/-- The gradient `∇G(U)_e ∈ su(N)` (note, Definition 2.7, quoting sections/07-large.tex:24): the vector
of the derivative at `0` of `X ↦ G(exp(X at e)U)` for the inner product of the Lie algebra. -/
def lieGrad (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (fun X : Lie N => G (expMul (atLink e X) U)) 0)

/-- The derivative of a function `F` of Lie algebra valued fields at `A` in the directions `X_i` at the
links `e_i` (note, Definition 2.18: "in unit directions `X ∈ su(N)` at the named links"): the mixed
derivative at `t = 0` of `t ↦ F(A + Σ_i t_i (X_i at e_i))`. -/
def dirDeriv {j : ℕ} (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) : ℝ :=
  iteratedFDeriv ℝ j (fun t : Fin j → ℝ => F (A + ∑ i, t i • atLink (es i) (Xs i))) 0
    fun i => Pi.single i 1

variable [CoordAbs R]

/-- A fixed decomposition into terms, each a function of the links of a finite set (note, Definition
2.18: "together with a fixed decomposition of `𝓡_m` into terms `𝔯`, each a function of finitely many
links"). Nothing here says that the terms sum to a given function: that is `Decomp.RealizesOn`; on
`ℤ⁴` the sum need not converge, and only the formal derivatives (`Decomp.FormalDeriv`) are used. -/
structure Decomp (R : Type) [CommRing R] [DecidableEq R] (N : ℕ) where
  /-- The index set of the terms. -/
  ι : Type
  /-- The terms. -/
  term : ι → Field R (Lie N) → ℝ
  /-- The finite set of links on which each term depends. -/
  supp : ι → Finset (Link R)
  dep : ∀ i, DependsOn (term i) (supp i : Set (Link R))

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Nodes.lean` -/

section

section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ}

/-- `D^lG(1)` as a form of Definition 2.7, for a function `G` of the links of the finite set `X`: at
links `e_1, …, e_l` of `X` the multilinear map `(X_1, …, X_l) ↦ D^lG(1)[X_1 at e_1, …, X_l at e_l]`
(the Core's `derivX` in the exponential chart at the flat field, composed with the insertions at the
links); `0` if some `e_i ∉ X`, where the derivative of a function of the links of `X` vanishes. -/
def derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ) : Form N l := fun es =>
  if h : ∀ i, es i ∈ X then
    (derivX G X 1 l).compContinuousLinearMap
      (fun i => ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨es i, h i⟩)
  else 0

/-- The links `X + x`. -/
def shiftLinks (x : Pt ℤ) (X : Finset (Link ℤ)) : Finset (Link ℤ) := X.image fun e => (e.1 + x, e.2)

/-- `D^lW(1)` for the formal cover sum `W = Σ_{x ∈ ℤ⁴} Σ_X a_X ∘ θ_x` on `ℤ⁴`, differentiated term by
term (Statements 2.16(b), 2.19; sections/03-perturbative.tex:10-12), for a **positive** order `l`
(the argument `1 ≤ l`; at `l = 0` the sum would be the divergent sum of the values, which
the note never uses): the sum over `(x, X)` of the derivative forms of `a_X ∘ θ_x`, a function of the
links `X + x`. The sum is a `tsum` of forms, coefficient by coefficient; `CoverFormSummable` says
that it converges absolutely, which for a family with part (i) of Definition d.admissible is
Statement 2.19 (expected). -/
def coverForm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (_hl : 1 ≤ l) : Form N l :=
  fun es => ∑' t : Pt ℤ × Finset (Link ℤ),
    derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es

/-- `π` is the Maxwell coefficient of the kernel `K` (sections/03-perturbative.tex:14: the unique `π`
with `|K̂(k) - π K̂₀(k)| ≤ C|k|³`): the rows `z ↦ K((0,i),(z,i'))` are absolutely summable, so that the
symbol `K.symbolK` is a convergent series and not a `tsum` default, and
`|K̂(k) - π K̂₀(k)| ≤ C|k|³` for every real `k`, with the Euclidean `|k|` (`kEuc`; note, Definition 4.1,
"Norms") and `|·|` the largest entry (`mnorm`). The number is unique when it exists
(`K̂₀(t e_1)_{22} = |e^{it} - 1|²`). "Maxwell coefficient one" (4.10, 6.1, 7.1) is `K.HasMaxwell 1`. -/
def Kern.HasMaxwell (K : Kern) (π : ℝ) : Prop :=
  (∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|) ∧
  ∃ C : ℝ, ∀ k : Dir → ℝ, mnorm (K.symbolK k - (π : ℂ) • symbolK0 k) ≤ C * kEuc k ^ 3

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Defs/Common.lean` -/

section

section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

/-- `V X V⁻¹ = V X V*` is again traceless and skew-Hermitian. -/
theorem adSU_mem (V : SU N) (X : Lie N) :
    (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) ∈ lieSub N := by
  have hX : X.mat ∈ lieSub N := (X : ↥(lieSub N)).2
  obtain ⟨hs, ht⟩ := hX
  have hV : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  refine ⟨?_, ?_⟩
  · rw [star_mul, star_mul, star_star, hs, neg_mul, mul_neg, mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, hV, one_mul, ht]

/-- The adjoint action `Ad_V X = V X V⁻¹` of `V ∈ SU(N)` on `𝔰𝔲(N)` (note, Statement 2.10,
"`L(VXV⁻¹) = V L(X) V⁻¹`"); `V⁻¹ = V*` on the unitary group. -/
def adSU (V : SU N) (X : Lie N) : Lie N :=
  ⟨(V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ), adSU_mem V X⟩

namespace Flow

variable {K : Construction N ε} (F : Flow K)

end Flow

/-- The orientation of the plaquettes in the plane of `e_1` and `e_2` (directions `0` and `1` of
`Dir`) (note, 4.18, 8.9, 9.1). -/
def plane12 : {ij : Dir × Dir // ij.1 < ij.2} := ⟨((0 : Dir), (1 : Dir)), by decide⟩

/-- The plaquette `p + j e_4`, `p` the plaquette at the origin in the plane of `e_1`, `e_2`
(`e_4` is the direction `3`) (note, 8.9, 9.1). -/
def plaqJ (j : ℕ) : Plaq ℤ := ((j : ℤ) • unit (3 : Dir), plane12)

/-- The signs of the four links of a plaquette in `curl` (`Plaq.links` order: `+, +, -, -`). -/
def plaqSign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- `E[(curl a)(p)(curl a)(p')]` for the real centred Gaussian field `a` with covariance kernel `Γ`:
`Σ_{s,s'} ±Γ(p_s, p'_{s'})` over the four links of each plaquette (a finite sum). -/
def curlCov (Γ : Kern) (p p' : Plaq ℤ) : ℝ :=
  ∑ s : Fin 4, ∑ s' : Fin 4, plaqSign s * plaqSign s' * Γ (p.links s) (p'.links s')

/-- `γ_m(j) = E[(curl a)(p)(curl a)(p + je_4)]` for the real centred Gaussian field `a` with the
covariance kernel of `C_m = C_{K_m}` (note, 8.9; the object of 4.18 at `p`, `p + je_4`). -/
def gammaM (p : BlockParams) (m j : ℕ) : ℝ :=
  curlCov (covKernel (Kseq p m).transInv) (plaqJ 0) (plaqJ j)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Paper/Defs/HS.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {L : ℕ+}

/-- `⟪X, [A, B]⟫ = -N⁻¹ Re tr(X (AB - BA))`, the inner product of the Lie algebra (01:52) with the
commutator. -/
def lieBracketPair (X A B : Lie N) : ℝ :=
  -((X.mat * (A.mat * B.mat - B.mat * A.mat)).trace).re / N

namespace HS

/-- The product of the Haar probability measures over a finite set `ι` of links (02:110, "the product of
the Haar measures"); Core `haarField L` for the links of a torus. -/
def haar (ι : Type) [Fintype ι] (N : ℕ) : Measure (ι → SU N) :=
  Measure.pi fun _ => haarSU N

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `e^{𝖷}U`, the field with the links `e^{𝖷_e}U_e` (02:106); Core `expMul` on a lattice. -/
def expMul (A : ι → Lie N) (U : ι → SU N) : ι → SU N := fun e => expSU (A e) * U e

/-- `∂_B F(U)`, the derivative of `t ↦ F(e^{tB}U)` at `t = 0` (02:106, "$\partial_{\mathsf X}F(U)$ is the
derivative of $F(e^{t\mathsf X}U)$ at $t=0$"). Mathlib's `deriv` is `0` where the function is not
differentiable; this is the paper's derivative where `t ↦ F(e^{tB}U)` is differentiable at `0`, which
every statement reading it asserts (smooth test functions in `IsExtDeriv`, `IsWeakGrad`;
`Flow.TransRegular` for the transition energies). -/
def vDeriv (F : (ι → SU N) → ℝ) (U : ι → SU N) (B : ι → Lie N) : ℝ :=
  deriv (fun t : ℝ => F (expMul (t • B) U)) 0

/-- `Hess F(U)(B,B)`, the second derivative of `t ↦ F(e^{tB}U)` at `t = 0` (02:108, "the Hessian
$\Hess F(U)(B,B)$ is the second derivative of $F(e^{tB}U)$ at $t=0$"). The paper's object where
`t ↦ F(e^{tB}U)` is twice differentiable near `0` (`C²` in `Flow.TransRegular`; Wilson's energy is
smooth). -/
def vHess (F : (ι → SU N) → ℝ) (U : ι → SU N) (B : ι → Lie N) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => F (expMul (t • B) U)) 0

/-- `‖B‖² = Σ_e |B_e|²` (02:106). -/
def vNormSq (B : ι → Lie N) : ℝ := ∑ e, ‖B e‖ ^ 2

/-- The classical gradient `∂F(U)` (02:106, "The gradient $\partial F(U)$ is the vector with
$\ip{\partial F(U)}{\mathsf X}=\partial_{\mathsf X}F(U)$"), link by link: the vector of the derivative
at `0` of `X ↦ F(e^{X at e}U)` (M1 `lieGrad` on a lattice). The paper's gradient where `F` is
differentiable; for `F ∈ H¹` the gradient is the weak one (`IsWeakGrad`). -/
def grad (F : (ι → SU N) → ℝ) (U : ι → SU N) (e : ι) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (fun X : Lie N => F (expMul (Pi.single e X) U)) 0)

/-- `⟨∂F(U), 𝖷⟩ = Σ_e ⟪∂_eF(U), 𝖷_e⟫` (02:106), with the classical gradient `grad`. -/
def gradPair (F : (ι → SU N) → ℝ) (U : ι → SU N) (X : ι → Lie N) : ℝ :=
  ∑ e, inner ℝ (grad F U e) (X e)

/-- A smooth function of the field (02:110, "for all smooth~$F$"): `a ↦ F(e^{a}U)` is `C^∞` near `a = 0`
at every field `U` (as the Core's `IsCk ⊤ F univ` on a lattice; tests/ProbePDEFR3.lean). -/
def IsSmooth (F : (ι → SU N) → ℝ) : Prop :=
  ∀ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ι → Lie N => F (expMul a U)) 0

/-- The pairs of a link and an element of the fixed orthonormal basis of the Lie algebra. -/
abbrev VecIdx (ι : Type) (N : ℕ) : Type := ι × LieIdx N

/-- The vector `u_a` at the link `e`, for `(e, a)`. -/
def basisAt (a : VecIdx ι N) : ι → Lie N := Pi.single a.1 (lieBasis N a.2)

/-- A two-form, by its components on pairs of basis vectors at links. -/
abbrev TwoForm (ι : Type) (N : ℕ) : Type := VecIdx ι N → VecIdx ι N → ℝ

/-- `|G|² = Σ_{a<b} G(a,b)² = ½ Σ_{a,b} G(a,b)²` for an antisymmetric `G`. -/
def twoNormSq (G : TwoForm ι N) : ℝ := (1 / 2) * ∑ a, ∑ b, G a b ^ 2

/-- The pointwise inner product `½ Σ_{a,b} G(a,b) G'(a,b)` of two-forms. -/
def twoInner (G G' : TwoForm ι N) : ℝ := (1 / 2) * ∑ a, ∑ b, G a b * G' a b

section Laws

variable (μ : Measure (ι → SU N))

/-- `μ` is a law of the subsection s.hs (02:110, "Let $\mu$ be a probability measure on the fields
whose density~$w$ with respect to the product of the Haar measures satisfies $a\le w\le A$ for two
numbers $A\ge a>0$"; 01:56): a probability measure with a measurable density `w` with respect to
`haar ι N` and `a ≤ w ≤ A` everywhere (a density bounded almost everywhere has such a version). -/
def IsLaw : Prop :=
  IsProbabilityMeasure μ ∧ ∃ (w : (ι → SU N) → ℝ) (a A : ℝ), 0 < a ∧ Measurable w ∧
    (∀ U, a ≤ w U ∧ w U ≤ A) ∧ μ = (haar ι N).withDensity (fun U => ENNReal.ofReal (w U))

/-- `g` is the divergence `∂*𝖷` of the vector field `𝖷` (02:110, "A \emph{vector field} is a measurable
map~$\mathsf X$ from fields to vectors with $\E\|\mathsf X\|^2<\infty$. Its \emph{divergence} is the
function $\partial^*\mathsf X\in L^2(\mu)$ with $\E\ip{\partial F}{\mathsf X}=\E[F\,\partial^*\mathsf X]$
for all smooth~$F$, if there is such a function"): `𝖷 ∈ L²(μ)` (so that the left side is an integral of
an integrable function), `g ∈ L²(μ)`, and the identity. -/
def IsDivergence (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) : Prop :=
  MemLp X 2 μ ∧ MemLp g 2 μ ∧ ∀ F : (ι → SU N) → ℝ, IsSmooth F →
    ∫ U, gradPair F U (X U) ∂μ = ∫ U, F U * g U ∂μ

/-- `G` is the exterior derivative `d𝖷` in the sense of distributions (02:110), with respect to Haar
measure, in the frame `R^e_A` (module doc): `𝖷` and the components of `G` are Haar integrable (so that
both sides are integrals of integrable functions), and for every smooth `φ` and all `a = (e, A)`,
`b = (f, B)` of basis vectors at links,
`∫ G(a,b) φ = ∫ (-⟨𝖷_f,B⟩ ∂_{A_e}φ + ⟨𝖷_e,A⟩ ∂_{B_f}φ + δ_{ef}⟨𝖷_e,[A,B]⟩ φ)`. The right side is
antisymmetric in `a`, `b`, so `G` is an alternating two-form almost everywhere. -/
def IsExtDeriv (X : (ι → SU N) → (ι → Lie N)) (G : (ι → SU N) → TwoForm ι N) : Prop :=
  Integrable X (haar ι N) ∧ (∀ a b, Integrable (fun U => G U a b) (haar ι N)) ∧
  ∀ φ : (ι → SU N) → ℝ, IsSmooth φ → ∀ a b : VecIdx ι N,
    ∫ U, G U a b * φ U ∂(haar ι N) =
      ∫ U, (-(inner ℝ (X U b.1) (lieBasis N b.2)) * vDeriv φ U (basisAt a)
        + inner ℝ (X U a.1) (lieBasis N a.2) * vDeriv φ U (basisAt b)
        + (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U) ∂(haar ι N)

/-- `𝖷 ∈ 𝔡(μ)` (02:110): a vector field ("a measurable map~$\mathsf X$ from fields to vectors with
$\E\|\mathsf X\|^2<\infty$") whose divergence exists and whose exterior derivative is square
integrable. The paper's space under `IsLaw μ`. -/
def InFd (X : (ι → SU N) → (ι → Lie N)) : Prop :=
  Measurable X ∧ MemLp X 2 μ ∧ (∃ g, IsDivergence μ X g) ∧ ∃ G, IsExtDeriv X G ∧ MemLp G 2 μ

/-- The energy `⟨𝖷, H𝖷⟩ = E[|∂*𝖷|² + |d𝖷|²]` (e.hsform) (02:111-115) of `𝖷 ∈ 𝔡(μ)`, as an infimum
over the square integrable witnesses (module doc); `⊤` if `𝖷 ∉ 𝔡(μ)`. -/
def energy (X : (ι → SU N) → (ι → Lie N)) : ℝ≥0∞ :=
  ⨅ (g : (ι → SU N) → ℝ) (G : (ι → SU N) → TwoForm ι N)
    (_ : InFd μ X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ),
    ∫⁻ U, ENNReal.ofReal (g U ^ 2 + twoNormSq (G U)) ∂μ

/-- The values `⟨𝖷, H𝖷⟩ + 2 E[f ∂*𝖷]` of the vector fields `𝖷 ∈ 𝔡(μ)` (with square integrable
witnesses `g = ∂*𝖷`, `G = d𝖷`), the set minimised in (e.cgm) (02:167). -/
def coupledValues (f : (ι → SU N) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → TwoForm ι N),
    InFd μ X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ ∧
    r = ∫ U, (g U ^ 2 + twoNormSq (G U)) ∂μ + 2 * ∫ U, f U * g U ∂μ}

/-- `min_{𝖷 ∈ 𝔡(μ)} {⟨𝖷, H𝖷⟩ + 2 E[f ∂*𝖷]}`, the minimum in (e.varmax) with the sign reversed (02:133),
(e.cgm) (02:167) and (e.wholeminimum) (01:77) with `f = ∂_Bτ`. A real `sInf`: the paper's minimum
`-var f` when `IsLaw μ` and `f ∈ L²(μ)` (module doc; Lemma l.hs). -/
def coupledMin (f : (ι → SU N) → ℝ) : ℝ := sInf (coupledValues μ f)

/-- `E_μ[∂_𝖷 F] = E_μ⟨∂F, 𝖷⟩` (01:56, 01:68) with the classical gradient: the paper's for smooth `F` (the
observables of Theorem F, Paper/Defs/Main.lean). For `F ∈ H¹` the least energies use the weak form
`E[F ∂*𝖷]` instead (`leastEnergy`); for smooth `F` and `𝖷 ∈ 𝔡(μ)` the two agree by the definition of the
divergence (tests/ProbePDEFR3.lean). -/
def meanGradPair (F : (ι → SU N) → ℝ) (X : (ι → SU N) → (ι → Lie N)) : ℝ :=
  ∫ U, gradPair F U (X U) ∂μ

/-- The least energy `min {⟨𝖷,H𝖷⟩ : 𝖷 ∈ 𝔡(μ), E_μ⟨∂F, 𝖷⟩ = 1}` (Lemma l.hs 02:136-140; 01:66-69,
01:120-124 for `F = ρ(U(p))`), in the weak form: the constraint is
`E_μ[F ∂*𝖷] = 1` for a divergence `∂*𝖷` of `𝖷`, which is `E_μ⟨∂F, 𝖷⟩` for `F ∈ H¹(μ)` (`IsWeakGrad`) and
reads no derivative of `F`, so `F` and a version of it which differs on a null set have the same least
energy (tests/ProbePDEFR3.lean). An infimum in `ℝ≥0∞` (`⊤` if no vector field satisfies the constraint).
The paper's minimum is for `F ∈ H¹(μ)` with `var_μ F > 0` (Lemma l.hs, 02:135); the value `1/var_μ F` on
`F ∈ L²(μ)` is its extension (weak form): when `IsLaw μ`, `F ∈ L²(μ)` and `var_μ F > 0` it is
`1/var_μ F`, finite, positive and attained at `𝖷_F/var F` (by (e.varmax) for the multiples of `𝖷`). -/
def leastEnergy (F : (ι → SU N) → ℝ) : ℝ≥0∞ :=
  ⨅ (X : (ι → SU N) → (ι → Lie N))
    (_ : InFd μ X ∧ ∃ g, IsDivergence μ X g ∧ ∫ U, F U * g U ∂μ = 1), energy μ X

/-- The least energy among the `𝖷 ∈ 𝔡(μ)` with `E_μ⟨∂F, 𝖷⟩ = 1` (in the weak form of `leastEnergy`) which
vanish outside the set `S` of links and depend only on the links of `S` (01:186, "which vanish outside
the internal links of $[-R,R]^4$ ... and depend only on these links"; 13:117), an infimum in `ℝ≥0∞`; the
paper's minimum under the conditions of `leastEnergy` when it is attained. -/
def leastEnergyIn (F : (ι → SU N) → ℝ) (S : Set ι) : ℝ≥0∞ :=
  ⨅ (X : (ι → SU N) → (ι → Lie N))
    (_ : InFd μ X ∧ (∀ U e, e ∉ S → X U e = 0) ∧
      (∀ U U' : ι → SU N, (∀ e ∈ S, U e = U' e) → X U = X U') ∧
      ∃ g, IsDivergence μ X g ∧ ∫ U, F U * g U ∂μ = 1),
    energy μ X

/-- `𝖷 = H⁻¹𝖸` for the self-adjoint operator `H` of the closed form (e.hsform) (02:123): `μ` is a law of
the subsection (`IsLaw`, under which `H` is defined and the form is coercive, 02:119-121), `𝖸` is
square integrable, `𝖷 ∈ 𝔡(μ)`, and for every `𝖹 ∈ 𝔡(μ)` the bilinear form
`E[∂*𝖷 ∂*𝖹 + ⟨d𝖷, d𝖹⟩]` equals `E⟨𝖸, 𝖹⟩`, for all witnesses of the divergences and of the exterior
derivatives which are square integrable (as in `energy`). Under these hypotheses
`𝖷` is unique almost everywhere (the form is coercive). For `F ∈ H¹` the solution `𝖷_F = H⁻¹∂F` of l.hs
is `IsInverse μ 𝖸 𝖷` for a weak gradient `𝖸` of `F` (`IsWeakGrad`). -/
def IsInverse (Y X : (ι → SU N) → (ι → Lie N)) : Prop :=
  IsLaw μ ∧ MemLp Y 2 μ ∧ InFd μ X ∧ ∀ Z : (ι → SU N) → (ι → Lie N), InFd μ Z →
    ∀ gX GX gZ GZ, IsDivergence μ X gX → IsExtDeriv X GX → MemLp GX 2 μ →
      IsDivergence μ Z gZ → IsExtDeriv Z GZ → MemLp GZ 2 μ →
      ∫ U, (gX U * gZ U + twoInner (GX U) (GZ U)) ∂μ = ∫ U, ∑ e, inner ℝ (Y U e) (Z U e) ∂μ

end Laws

end HS

/-- `∂_B F(U)` on a torus (02:106): `HS.vDeriv` at the links of the torus. -/
def vDeriv (F : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    ℝ :=
  HS.vDeriv F U B

/-- `Hess F(U)(B,B)` on a torus (02:108): `HS.vHess` at the links of the torus. -/
def vHess (F : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    ℝ :=
  HS.vHess F U B

/-- `‖B‖² = Σ_e |B_e|²` (02:106) on a torus: `HS.vNormSq`. -/
def vNormSq (B : Field (Torus L) (Lie N)) : ℝ := HS.vNormSq B

/-- The pairs of a link of the torus and an element of the fixed orthonormal basis of the Lie algebra. -/
abbrev LinkIdx (L : ℕ+) (N : ℕ) : Type := HS.VecIdx (Link (Torus L)) N

/-- The vector `u_a` at the link `e` of the torus, for `(e, a)`: `HS.basisAt`. -/
def basisAt (a : LinkIdx L N) : Field (Torus L) (Lie N) := HS.basisAt a

section HSDefs

variable (μ : Measure (Field (Torus L) (SU N)))

/-- `μ` is a law of the subsection s.hs on a torus (02:110; 01:56): `HS.IsLaw`, with Haar measure
`HS.haar (Link (Torus L)) N = haarField L`. -/
def IsHSLaw : Prop := HS.IsLaw μ

/-- The minimum in (e.cgm) (02:167) and (e.wholeminimum) (01:77) on a torus: `HS.coupledMin`. -/
def hsCoupledMin (f : Field (Torus L) (SU N) → ℝ) : ℝ := HS.coupledMin μ f

/-- `E_μ⟨∂F, 𝖷⟩` on a torus with the classical gradient (01:56, 01:68): `HS.meanGradPair`; the paper's
for smooth `F`. -/
def meanGradPair (F : Field (Torus L) (SU N) → ℝ)
    (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : ℝ :=
  HS.meanGradPair μ F X

/-- The least energy (Lemma l.hs 02:136-140; 01:66-69, 01:120-124) on a torus: `HS.leastEnergy`, with
the weak constraint `E_μ[F ∂*𝖷] = 1`. -/
def leastEnergy (F : Field (Torus L) (SU N) → ℝ) : ℝ≥0∞ := HS.leastEnergy μ F

/-- The least energy among the vector fields of the set `S` of links of the torus (01:186; 13:117):
`HS.leastEnergyIn`, with the weak constraint. -/
def leastEnergyIn (F : Field (Torus L) (SU N) → ℝ) (S : Set (Link (Torus L))) : ℝ≥0∞ :=
  HS.leastEnergyIn μ F S

/-- `𝖷 = H⁻¹𝖸` on a torus (02:123): `HS.IsInverse` (which contains `IsHSLaw μ`). -/
def IsHSInverse (Y X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop := HS.IsInverse μ Y X

end HSDefs

/-- The bilinear form of a quadratic form `Q` on vectors, `(Q(B+C) - Q(B) - Q(C))/2` (polarisation; the
paper's bilinear form when `Q` is a quadratic form, as `cgm_m(V)` is). -/
def bilinOf (Q : Field (Torus L) (Lie N) → ℝ) (B C : Field (Torus L) (Lie N)) : ℝ :=
  (Q (B + C) - Q B - Q C) / 2

/-- The number `Q(e,f)` of a quadratic form whose block at `(e,f)` is a multiple of the identity of the
Lie algebra (01:97, "the block of $\cgm_m(1)$ at $(e,f)$ is a multiple $\cgm_m(1)(e,f)$ of the
identity"): the trace of the block divided by the dimension `N² - 1 > 0` (`N ≥ 2`). It is that multiple
whenever the block is one, which the paper proves for `cgm_m(1)` (01:97). -/
def blockScalar (Q : Field (Torus L) (Lie N) → ℝ) (e f : Link (Torus L)) : ℝ :=
  (Fintype.card (LieIdx N) : ℝ)⁻¹ *
    ∑ a, bilinOf Q (atLink e (lieBasis N a)) (atLink f (lieBasis N a))

/-- The matrix of a quadratic form in the basis vectors at links. -/
def formMat (Q : Field (Torus L) (Lie N) → ℝ) : Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => bilinOf Q (basisAt a) (basisAt b)

/-- The operator norm in `ℓ²` (01:174, "$\|\cdot\|$ for the operator norm in~$\ell^2$"). -/
def matOpNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖

/-- The cube of side `s` with lower corner `a` in the torus: the points `x` with `x_i - a_i ∈
{0, …, s}` for every `i` (01:178, "every fixed cube~$Y$ of side at most …"). The side counts links, as
in 13:109 ("a cube of side two"), so the cube has `s + 1` points in each direction. For
`s = L - 1` it contains every point of the torus. Its links in `[·]_Y` (01:174) are its internal links
(13:6, "The \emph{internal links} of a cube are the links with both endpoints in it"),
`internalLinks (torusCube a s)`; for `s = L - 1` these are all links of the torus.
-/
def torusCube (a : Pt (Torus L)) (s : ℕ) : Set (Pt (Torus L)) :=
  {x | ∀ i, ((x i - a i : Torus L).val) ≤ s}

open Classical in
/-- The restriction of a matrix to a set `S` of links, by zeros elsewhere: `[M]_Y` of 01:174 for
`S = internalLinks Y`. -/
def restrictLinks (S : Set (Link (Torus L))) (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) :
    Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => if a.1 ∈ S ∧ b.1 ∈ S then M a b else 0

/-- The cube `[-R, R]⁴` around the origin of the torus (01:186), for `2R + 1 < L` (then it does not
wrap around the torus). -/
def centredCubeT (R : ℕ) : Set (Pt (Torus L)) := {x | ∀ i, CoordAbs.cabs (x i) ≤ R}

/-- The internal links of a set `Y` of points, those with both endpoints in `Y` (01:186; 13:6). -/
def internalLinks (Y : Set (Pt (Torus L))) : Set (Link (Torus L)) := {e | e.1 ∈ Y ∧ e.tgt ∈ Y}

/-- The plaquette at the origin in the plane of `e_1` and `e_2` (01:120). -/
def plaq0 (L : ℕ+) : Plaq (Torus L) := (0, plane12)

/-- `F(U) = ρ(U(p))` for the plaquette `p` at the origin in the plane of `e_1`, `e_2` (01:120). -/
def plaqRho (U : Field (Torus L) (SU N)) : ℝ := rho (hol U (plaq0 L))

/-- `V[x,y]`, the ordered product of `V` along a fixed shortest path of links from `x` to `y` along the
coordinate directions, with the reverse path from `y` to `x` (01:170, "For two points $x$ and~$y$ we fix
a shortest path of links from $x$ to~$y$ along the coordinate directions, and we use the reverse path
from $y$ to~$x$"). The fixed choice: if `x ≤ y` in the lexicographic order of the coordinates
`(x_1.val, …, x_4.val)`, the path from `x` which changes the coordinates `x_1, …, x_4` in this order,
each by its representative of least absolute value (M1 `pathProd`); otherwise the reverse of the fixed
path from `y` to `x`, whose ordered product (with the inverse for a link traversed backwards) is the
inverse of the product along the path from `y`. Hence `V[y,x] = V[x,y]⁻¹` for `x ≠ y`
and `V[x,x] = 1`. -/
def transportProd (V : Field (Torus L) (SU N)) (x y : Pt (Torus L)) : SU N :=
  open Classical in
  if toLex (fun i => (x i).val) ≤ toLex (fun i => (y i).val) then
    pathProd V x (fun i => ZMod.valMinAbs (y i - x i))
  else (pathProd V y (fun i => ZMod.valMinAbs (x i - y i)))⁻¹

/-- The matrix of `K[V](e,f) = K^Λ(e,f) Ad_{V[x,y]}` (01:170-174) for a scalar kernel `K` on `ℤ⁴`,
summed over the periodic images (M1 `perKern`), in the basis vectors at links: the entry at
`((e,a),(f,b))` is `K^Λ(e,f) ⟪u_a, Ad_{V[x,y]} u_b⟫`, `x`, `y` the initial points of `e`, `f`. The
paper's matrix when the rows of `K` are summable and `K` is invariant under the translations of the
period (then `perKern` is the periodic kernel); both hold for `K_m` (Lemma l.km), and statements reading
`Flow.Ktransported` assert them (`Construction.KmDomain`, Paper/Defs/Coupling.lean). -/
def transportedKern (K : Link ℤ → Link ℤ → ℝ) (V : Field (Torus L) (SU N)) :
    Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => perKern L L K a.1 b.1 *
    inner ℝ (lieBasis N a.2) (adSU (transportProd V a.1.1 b.1.1) (lieBasis N b.2))

/-- The normaliser `z(γ) = ∫ exp(-γρ) dHaar` of the law of one noise variable (02:14, the Core's
`noiseLaw`); positive and finite, since `0 ≤ ρ ≤ 2`. -/
def noiseNorm (N : ℕ) (γ : ℝ) : ℝ := ∫ V, Real.exp (-γ * rho V) ∂(haarSU N)

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem def_of_le {k m : ℕ} (hm : F.Def m) (h : k ≤ m) : F.Def k :=
  ⟨le_trans h hm.1, fun i hi => hm.2 i (lt_of_lt_of_le hi h)⟩

/-- The transition density of `U_{m+1}` given `U_m = U`, with respect to the product of the Haar
measures: `Ξ(U,V) / z(β_m)^{|links|}` (02:157, "the transition density ... is $\Xi(U,\cdot\,)$ up to a
constant factor"; the factor is that of the noise law). -/
def transStep (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) : ℝ :=
  F.Xi m hm1 U V / noiseNorm N (F.βs m) ^ Fintype.card (Link (Torus (F.side (m + 1))))

/-- The transition density `p_{k,m}(U,V)` of `U_m` given `U_k = U`, `k < m` (02:200, "Let $0\le k<m$
and let $U_m$ be defined"), by the Chapman–Kolmogorov recursion over the steps of the Markov chain
(02:200, "The fields $U_k,\ldots,U_m$ form a Markov chain"). -/
def transDens (k : ℕ) :
    (m : ℕ) → F.Def m → k < m → F.Fine k → Field (Torus (F.side m)) (SU N) → ℝ
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | m + 1, hm, hk, U, V =>
      if h : k = m then F.transStep m hm (h ▸ U) V
      else ∫ W, transDens k m hm.prev (by omega) U W * F.transStep m hm W V ∂(haarField (F.side m))

/-- `τ_{k,m}(U,V) = -log p_{k,m}(U,V)` (02:200, "minus the logarithm of the transition density of~$U_m$
given $U_k=U$"), for `k < m`. `τ_{m-1,m}` differs from `tauStep` by a constant. The density is positive
(02:219), so the logarithm is the paper's. -/
def tauKM (k m : ℕ) (hm : F.Def m) (hk : k < m) (U : F.Fine k)
    (V : Field (Torus (F.side m)) (SU N)) : ℝ :=
  -Real.log (F.transDens k m hm hk U V)

/-- The law `μ^{(k)}_V` of `U_k` given `U_m = V` (02:202; 01:72 for `k = 0`): the law `μ_k` with the
density `p_{k,m}(·,V)`, normalised. Its density with respect to Haar measure is proportional to
`e^{-H_k(U) - τ_{k,m}(U,V)}`. For `k = m - 1` it is the law `μ_V` of 02:162. The paper's law when the
normaliser `ν(univ)` is positive and finite; the statements assert more, that it is a law of the
subsection s.hs (`IsHSLaw`, in `TransRegular`), as 02:162 and 02:219 prove. -/
def lawGiven (k m : ℕ) (hm : F.Def m) (hk : k < m) (V : Field (Torus (F.side m)) (SU N)) :
    Measure (F.Fine k) :=
  let ν := (F.law k (F.def_of_le hm hk.le)).withDensity
    (fun U => ENNReal.ofReal (F.transDens k m hm hk U V))
  (ν Set.univ)⁻¹ • ν

/-- The right side of (e.composed) (02:207-209):
`E^{(k)}_V[Hess_V τ_{k,m}(B,B)] + min_𝖷 {⟨𝖷,H^{(k)}_V𝖷⟩ + 2E^{(k)}_V[∂_Bτ_{k,m} ∂*𝖷]}`. For `k = 0`
this is (e.wholeminimum) (01:75-79), and for `k = m - 1` it is (e.cgm) (02:165-168) (the constant by
which `τ_{m-1,m}` and `-log Ξ` differ has no derivatives in `V`). The paper's object under
`TransRegular F k m hm hk`. -/
def cgmFrom (k m : ℕ) (hm : F.Def m) (hk : k < m) (V : Field (Torus (F.side m)) (SU N))
    (B : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  ∫ U, vHess (fun V' => F.tauKM k m hm hk U V') V B ∂(F.lawGiven k m hm hk V) +
    hsCoupledMin (F.lawGiven k m hm hk V) (fun U => vDeriv (fun V' => F.tauKM k m hm hk U V') V B)

/-- **The coarse-grained matrix** `cgm_m(V)(B,B)` at scale `ℓ_m` (01:75-79, (e.wholeminimum), a
minimum over the variations of `U_0`), and `cgm_0(V) = Hess H_0(V)`, the Hessian of Wilson's energy
(01:79). The paper's object under `TransRegular F 0 m hm h` for `m > 0` (module doc), which every
statement reading it asserts (Paper/Defs/Main.lean, `ObservedUpTo`). -/
def cgm (m : ℕ) (hm : F.Def m) (V : Field (Torus (F.side m)) (SU N))
    (B : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  if h : 0 < m then F.cgmFrom 0 m hm h V B else vHess (wilsonEnergy (F.side m) (F.βs 0)) V B

/-- The conditions under which `cgmFrom k m` is the paper's minimum, which the paper proves (02:162,
"$1\ge\Xi\ge\exp(-8\beta_m|\Lambda_{m+1}|)$"; 02:186, proof of p.exactstep: "$\tre$ is smooth in~$V$
with derivatives bounded uniformly in~$U$"; 02:219, proof of p.composed: "$\tre_{k,m}$ is smooth
in~$V$, we may differentiate under the expectation, and the density of~$\mu^{(k)}_V$ lies between two
positive constants"): the transition density `p_{k,m}(U,V)` is positive (so `τ_{k,m} = -log p_{k,m}`
is the paper's logarithm); for every `V` the law `μ^{(k)}_V` is a law of the subsection s.hs
(`IsHSLaw`; in particular its normaliser is positive and finite); and the transition energy `τ_{k,m}`
is regular in `V`: for every `U` it is `C²` in the links of the coarse torus (Core `IsCk 2`, so that
`Hess_V τ_{k,m}(B,B)` is a quadratic form and `∂_Bτ_{k,m}` is linear in `B`; then `cgm_m(V)` is a
quadratic form and `formMat` gives its matrix), along every line `t ↦ e^{tB}V` it is
`C²`, and its first two derivatives are measurable in `U` and bounded by `C‖B‖` and `C‖B‖²` uniformly
in `U` and `V` (so `∂_Bτ_{k,m} ∈ L²(μ^{(k)}_V)` and `Hess_V τ_{k,m}(B,B)` is integrable). -/
def TransRegular (k m : ℕ) (hm : F.Def m) (hk : k < m) : Prop :=
  (∀ (U : F.Fine k) (V : Field (Torus (F.side m)) (SU N)), 0 < F.transDens k m hm hk U V) ∧
  (∀ U : F.Fine k, IsCk 2 (fun V' => F.tauKM k m hm hk U V') Finset.univ) ∧
  (∀ V : Field (Torus (F.side m)) (SU N), IsHSLaw (F.lawGiven k m hm hk V)) ∧
  ∃ C : ℝ, ∀ (V : Field (Torus (F.side m)) (SU N)) (B : Field (Torus (F.side m)) (Lie N)),
    Measurable (fun U => vDeriv (fun V' => F.tauKM k m hm hk U V') V B) ∧
    Measurable (fun U => vHess (fun V' => F.tauKM k m hm hk U V') V B) ∧
    ∀ U : F.Fine k, ContDiff ℝ 2 (fun t : ℝ => F.tauKM k m hm hk U (expMul (t • B) V)) ∧
      |vDeriv (fun V' => F.tauKM k m hm hk U V') V B| ≤ C * Real.sqrt (vNormSq B) ∧
      |vHess (fun V' => F.tauKM k m hm hk U V') V B| ≤ C * vNormSq B

/-- **The coarse-grained coefficient** `ā_m = -½ Σ_x |x_1|² cgm_m(1)((0,2),(x,2))` ((e.measuremaxwell)
01:97-102): the sum over the points of the torus of `U_m`, `|x_1|` the distance of the first coordinate
from zero on the torus (Core `CoordAbs`), `(x,2)` the link in the direction `e_2` (index `1`), and
`cgm_m(1)(e,f)` the scalar of the block (`blockScalar`). The paper's number when `cgm_m` is (the
conditions of `cgm`); statements which take its logarithm or powers also assert `ā_m ≥ 3`
(01:178, "In the setting of Theorem~\ref{t.maxwellflow}"). -/
def abar (m : ℕ) (hm : F.Def m) : ℝ :=
  -(1 / 2) * ∑ x : Pt (Torus (F.side m)),
    ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 * blockScalar (F.cgm m hm 1) ((0 : Pt (Torus (F.side m))), 1) (x, 1)

/-- The least energy `cgm_{*,m}` (01:120-124): `min {⟨𝖷,H_m𝖷⟩ : 𝖷 ∈ 𝔡(μ_m), E_m[∂_𝖷 ρ(U(p))] = 1}`,
an infimum in `ℝ≥0∞` (`leastEnergy`, whose weak constraint `E_m[ρ(U(p)) ∂*𝖷] = 1` is this one, since
`ρ(U(p))` is smooth); the paper's number when `IsHSLaw μ_m`, and real when it is finite
(statements reading it assert `IsHSLaw μ_m` and `0 < cgm_{*,m} < ⊤`). -/
def cgmStar (m : ℕ) (hm : F.Def m) : ℝ≥0∞ := leastEnergy (F.law m hm) plaqRho

/-- The Dirichlet least energy `cgm^D_{m,R}` (01:186), for an integer `R ≥ 2` with `2R + 1 < L/ℓ_m`
(the domain, which statements reading it assert): the least energy among the `𝖷 ∈ 𝔡(μ_m)` with
`E_m[∂_𝖷 ρ(U(p))] = 1` (in the weak form of `leastEnergyIn`) which vanish outside the internal links of
`[-R,R]⁴` and depend only on these links. -/
def cgmDir (m : ℕ) (hm : F.Def m) (R : ℕ) : ℝ≥0∞ :=
  leastEnergyIn (F.law m hm) plaqRho (internalLinks (centredCubeT R))

/-- The matrix of `K_m[V]` on the torus of `U_m` (01:170-174), with `K_m` the M1 `Kseq` of the
construction's parameters. -/
def Ktransported (m : ℕ) (V : Field (Torus (F.side m)) (SU N)) :
    Matrix (LinkIdx (F.side m) N) (LinkIdx (F.side m) N) ℝ :=
  transportedKern (Kseq K.params m) V

end Flow

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Paper/Defs/Exit.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

/-- `Φ(x) = x - (51/121) κ log x` (04-energy.tex:281, "Let $\Phi(x)\coloneqq x-\nf{51}{121}\,\kappa\log x$").
The paper uses it on `[κ, ∞)`; the formula is total, and it is the paper's `Φ` for `x > 0` only (Lean's
`log` is `0` at `0` and even). Every statement which reads it, through `exitSteps`, asserts
`ExitSetting`, which gives `β ≥ β̄ > 0`. -/
def exitPhi (N : ℕ) (x : ℝ) : ℝ := x - 51 / 121 * kappa N * Real.log x

/-- The number of steps `n(β)`, the least `n ∈ ℕ` with `h₀ = β_* + κ n log b ≥ Φ(β)` (04-energy.tex:302,
"We choose $n$ as the smallest integer with $h_0\ge\Phi(\beta)$"; `h₀` is `hseq … n 0`,
02-construction.tex:83). Since `κ log b > 0` (`b ≥ 3`), the least such `n` is the ceiling below for every
real `β`; the formula is exact. It is the paper's `n(β)` for `β > 0` (where `Φ` is the paper's), which
every statement reading it gets from `ExitSetting`. -/
def Construction.exitSteps (K : Construction N ε) (β : ℝ) : ℕ :=
  ⌈(exitPhi N β - K.βstar) / (kappa N * Real.log K.b)⌉₊

/-- `M` is the exit level for `δ` and `β`: `ℓ_M = b^M ≤ R_e < b^{M+1}`, i.e. the largest integer with
`ℓ_M ≤ R_e` (01-results.tex:44, "Let $M$ be the largest integer with $\ell_M\le R_e$"; `R_e` is
`exitRadius N δ β`, (e.Re) 01:38-41). A predicate: such an `M` exists exactly when `R_e ≥ 1`, and it is
then unique. The same form as the Core's `CoreTheoremA`. It is the paper's level for `δ > 0` and `β > 0`
(01:42, "$\delta>0$"); for `δ ≤ 0` no `M` has the property. Every statement which quantifies over the
levels asserts `ExitSetting`, which gives `δ > 0`, `β ≥ β̄ > 0` and the existence of `M`. -/
def Construction.IsExitLevel (K : Construction N ε) (δ β : ℝ) (M : ℕ) : Prop :=
  (K.b : ℝ) ^ M ≤ exitRadius N δ β ∧ exitRadius N δ β < (K.b : ℝ) ^ (M + 1)

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The side `L = bⁿ L'` of the torus of `U_0` of the flow (01-results.tex:50; the Core's
`sideAt … 0`). -/
abbrev sideL : ℕ+ := F.side 0

/-- The side of the flow is allowed for `j` and `M`: a multiple of `L₁ ℓ_M = L₀ b^j b^M`
(01-results.tex:44, "We call the sides~$L$ which are multiples of $L_1\ell_M$ \emph{allowed}"). -/
def IsAllowed (j M : ℕ) : Prop := ((K.sideA j M : ℕ+) : ℕ) ∣ (F.sideL : ℕ)

/-- The flow is a history for the exit data `j`, `β`, `M` of the theorems: `n = n(β)`, `β_0 = β`, and
its side is allowed (04-energy.tex:273, "let $L$ be a multiple of~$L_1\ell_M$. Then $n$ can be chosen,
depending only on~$\beta$ and~$N$"). -/
def IsExitFlow (j : ℕ) (β : ℝ) (M : ℕ) : Prop :=
  F.n = K.exitSteps β ∧ F.βs 0 = β ∧ F.IsAllowed j M

end Flow

/-- **The shared exit data** `(δ, j, β̄)` of the main theorems (01-results.tex:44, "All theorems and the
corollary of this section use the same $\delta$, $L_1$ and~$\bar\beta$").
It says: `δ > 0`, `β̄ > 0`, and for every `β ≥ β̄` the exit level `M` exists (`R_e ≥ 1`, 04:315), the
number of steps `n = n(β)` satisfies `M < n ≤ M + j` (04:322, "$M<n$ because $h_M>\beta_*=h_n$"; 04:324,
"$n-M<2+\log(1/\delta)/\log b\le j$", so that every allowed side is a multiple of `L₀ bⁿ`, as Axiom
a.step requires), and `β` lies in the range `[h₀/2, 2h₀]` of Axiom a.step (04:307, "and
$h_0/2\le\beta\le2h_0$ if $\beta$ is large").

These are the arithmetic conditions of Corollary c.exit, on the numbers alone: under them a history
exists for every allowed side (`Flow.exists_flow`; tests/ProbeB1R.lean), so that the theorems, which
quantify over histories, are not vacuous, and they are satisfiable (tests/ProbeB2R.lean). The
conclusions of c.exit about the histories (the fields `U_m` up to `M + β_M/C`, the floor `β_**` and the
band of `β_M`, `y_m > 0` and (e.clock)) are proved by the paper, not assumed: they are the predicate
`ExitAt C β_** δ j β̄` (Paper/Defs/Main.lean), which the joint statement `CoreMain` asserts for some `C`
and `β_**`. The smallness of `δ` (04:315, "$\kappa\log(1/\delta)\ge2\max\{h_*,\beta_{**}\}$", with
constants of the proof) is not part of the setting; its consequences `β_M ≥ ½ κ log(1/δ)` and
`β_M ≥ β_**` are part of `ExitAt`. -/
def Construction.ExitSetting (K : Construction N ε) (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  0 < δ ∧ 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ, K.IsExitLevel δ β M ∧
    M < K.exitSteps β ∧ K.exitSteps β ≤ M + j ∧
    hseq N K.b K.βstar (K.exitSteps β) 0 / 2 ≤ β ∧ β ≤ 2 * hseq N K.b K.βstar (K.exitSteps β) 0

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Paper/Defs/Perturbative.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- Two fields of `ℤ⁴` which differ at finitely many links. -/
def FinDiff (U V : Field ℤ (SU N)) : Prop := {e : Link ℤ | U e ≠ V e}.Finite

/-- `W(V) - W(U)` for the formal sum `W = Σ_x Σ_X a_X ∘ θ_x` (03:8-12), for fields which differ at
finitely many links: the sum of the differences of the terms. A real `tsum`; the terms are absolutely
summable for the functions of part (i) of d.admissible (the weights `exp(c d(X))`; 03:12, "These are
absolutely convergent sums"), so it is the paper's difference for a `LocalAction`. -/
def LocalTerms.diff (W : LocalTerms N c Cj) (U V : Field ℤ (SU N)) : ℝ :=
  ∑' t : Pt ℤ × Finset (Link ℤ), (W.a t.2 (translate t.1 V) - W.a t.2 (translate t.1 U))

/-- **A local action** (03:8-12, "A \emph{local action} is a formal sum $W(U)=\sum_{x\in\Z^4}\sum_X
a_X(\theta_xU)$, where the functions~$a_X$ are as in part~(i) of Definition~\ref{d.admissible} and
vanish at the flat field, and $W$ is invariant under the symmetries of~$\Z^4$"), with the constants
`c`, `C_j` of part (i). -/
structure LocalAction (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) extends LocalTerms N c Cj where
  /-- "and vanish at the flat field". -/
  flat : ∀ X, a X 1 = 0
  /-- "and $W$ is invariant under the symmetries of~$\Z^4$", for the formal sum. -/
  symm : ∀ (Θ : Sym ℤ) (U V : Field ℤ (SU N)), FinDiff U V →
    toLocalTerms.diff (Θ.pull U) (Θ.pull V) = toLocalTerms.diff U V

/-- The difference `Σ_p (ρ(V(p)) - ρ(U(p)))` of Wilson's action `Σ_p ρ(U(p))` on `ℤ⁴` (03:12, "An
example is Wilson's action"). -/
def wilsonDiff (U V : Field ℤ (SU N)) : ℝ := ∑' p : Plaq ℤ, (rho (hol V p) - rho (hol U p))

/-- `π(W) = π`: the Maxwell coefficient of the local action (03:14-17, "there is a unique number~$\pi(W)$
... with $|\hat K(k)-\pi(W)\,\hat K_0(k)|\le C|k|^3$"), for the kernel `K` of its second derivative at
the flat field (Core `LocalTerms.kernel`). -/
def LocalAction.HasMaxwell (W : LocalAction N c Cj) (π : ℝ) : Prop := W.kernel.HasMaxwell π

/-- The fine side `b L_c` of a coarse torus of side `L_c`. -/
def Construction.fineSide (K : Construction N ε) (Lc : ℕ+) : ℕ+ :=
  ⟨K.b * Lc, Nat.mul_pos (by have := K.three_le_b; omega) Lc.pos⟩

/-- The field which is one on the tree `𝒯` (02, s.hs; M1 `inTreeT`) and equals `U` elsewhere. -/
def treeOne (b : ℕ) {L : ℕ+} (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if inTreeT b e then 1 else U e

/-- `Q_e(U)` near the flat field: the translate by `b y` of the Core's local function `q i` at the
periodic extension of `U`, for the coarse link `e = (y, i)` (part (iii) of Axiom a.average; 03:63,
"$Q_e$ is the function in this part"). The fine side `L_f` is a parameter (so that the formula
applies on the tori `Λ_m`, `Λ_{m+1}` of a flow); the formula is the paper's `Q_e(U,ω)` when
`L_f = b L_c` (`K.fineSide Lc`, the only side at which it is used here) and part (iii) applies (the
plaquettes near `e` at most `δ₀`). -/
def Construction.qLocal (K : Construction N ε) {Lc Lf : ℕ+} (U : Field (Torus Lf) (SU N))
    (e : Link (Torus Lc)) : SU N :=
  K.q e.2 (translate (coarseZ K.b (liftPt e.1)) (periodic Lf U))

/-- The integral of (e.laplace) (03:58-65): over the fine fields which are one on the tree and have
`|U_e| ≤ c'` on the other links, of `exp(-Σ_h β^{1-h} W_h(U) - β Σ_e ρ(V_e Q_e(U)⁻¹))` at
`V = exp(β^{-1/2} B)`, with respect to the Haar measure of the links outside the tree. The paper's integral
in the domain `LaplaceIntDomain K c' β` (`β > 0`, `0 < c' ≤ δ₀/4`): there the integrand is
positive and bounded on a set of positive measure, so the integral is positive and finite and its logarithm
is the paper's. -/
def laplaceInt (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (c' β : ℝ) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∫ U, (if ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c' then
      Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus (treeOne K.b U)) -
        β * ∑ e, rho (expField (β ^ (-(1 : ℝ) / 2) • B) e * (K.qLocal (treeOne K.b U) e)⁻¹))
    else 0) ∂(haarField (K.fineSide Lc))

/-- **The block average on a torus** (03:58-70): `P_j`, `j ≥ 0`, are the coefficients of the asymptotic
expansion (e.series) in powers of `β^{-1/2}` of `-log` of the Laplace integral, up to a term which does
not depend on `B` (normalised by subtracting the value at `B = 0`, 08:102), for every radius `c'` of the
region of integration up to some `c₀ ≤ δ₀/4` (03:63, "where $c$ is so small that part~(iii) of
Axiom~\ref{a.average} applies": a link at most `c'` gives plaquettes at most `4c' ≤ δ₀`), and `β > 0`.
`P_0(B) = ½⟨B, K'B⟩` and the `P_j`, `j ≥ 1`, are the polynomials of (e.series); asymptotic expansions
are unique, so the `P_j` are characterised; that they are polynomials of degree at most `j + 2` with the
parity of `j` (03:70) is a statement of the paper, not part of the characterisation. The paper defines
the block average when the second derivative of `W_0` at the flat field satisfies the bounds of part
(ii) of d.admissible (03:58, "Let $W_0,\ldots,W_q$ be local actions such that the second derivative $K$
of $W_0$ at the flat field satisfies the bounds in part~(ii)"), which the property contains (with a
constant `C > 0`), and the logarithms are read where both Laplace integrals are
positive, which the property asserts at every `β` it uses (positivity entails integrability, since a
Bochner integral of a non-integrable function is `0`). -/
def IsTorusBlockAverage (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (P : ℕ → Field (Torus Lc) (Lie N) → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ SecondDerivBounds (W 0).toLocalTerms C) ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 4 ∧ ∀ c' : ℝ, 0 < c' → c' ≤ c₀ →
    ∀ (B : Field (Torus Lc) (Lie N)) (J : ℕ), ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      0 < laplaceInt K W Lc c' β B ∧ 0 < laplaceInt K W Lc c' β 0 ∧
      |(-Real.log (laplaceInt K W Lc c' β B) + Real.log (laplaceInt K W Lc c' β 0)) -
        ∑ j ∈ Finset.range (J + 1), β ^ (-(j : ℝ) / 2) * P j B| ≤ C * β ^ (-((J : ℝ) + 1) / 2)

/-- **The block average with parameter `β` on `ℤ⁴`** (03:72, "As the side tends to infinity the
coefficients converge, and we keep the notation~\eqref{e.series} for the limit, which is a formal series
in the fields on~$\Z^4$"): the formal series is given by its coefficients, the forms `P j l` on `ℤ⁴`
(M1 `Form`), `P_j(B) = Σ_l (1/l!) P_{j,l}(B, …, B)`; the coefficient of `P_{j,l}` at the links
`e_1, …, e_l` in the directions `X_1, …, X_l` is the limit, as the coarse side `L_c` tends to infinity,
of the mixed derivative at `B = 0` of the torus coefficient `P_j` at the projected links (M1
`dirDeriv`). The torus coefficients are smooth (they are polynomials, 03:70; asserted, so that `dirDeriv`
is not Mathlib's default `0` of a non-differentiable function), and the domain of the
block average (part (ii) of d.admissible for `W_0`) is carried by `IsTorusBlockAverage`. A formal series is
used only through these coefficients, as local actions are (03:12). -/
def IsBlockAverage (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (P : ℕ → (l : ℕ) → Form N l) : Prop :=
  ∃ Ptor : (Lc : ℕ+) → ℕ → Field (Torus Lc) (Lie N) → ℝ,
    (∀ Lc, IsTorusBlockAverage K W Lc (Ptor Lc)) ∧
    (∀ (Lc : ℕ+) (j : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ptor Lc j)) ∧
    ∀ (j l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Filter.Tendsto (fun Lc : ℕ+ => dirDeriv (Ptor Lc j) 0 (fun i => projLink Lc (es i)) Xs)
        Filter.atTop (nhds (P j l es Xs))

/-- The `n`-th Taylor coefficient at `0` of a function of one real variable. -/
def taylorCoeff (n : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv n f 0 / n.factorial

/-- The coefficient of `β^{-j/2}` in the expansion of `Σ_{h ≤ q} (β')^{1-h} W'_h(exp(β^{-1/2}B))` with
`β' = β + Σ_{h=1}^q a_h β^{1-h}` (p.perturbative (iii), 03:81-84), for a finitely supported `B`: with
`s = β^{-1/2}`, the coefficient of `s^j` in `Σ_h s^{2h-2} (1 + Σ_{h'} a_{h'} s^{2h'})^{1-h} W'_h(e^{sB})`. -/
def reproducedCoeff {q : ℕ} (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j : ℕ)
    (B : Link ℤ →₀ Lie N) : ℝ :=
  ∑ h : Fin (q + 1), if 2 * (h : ℕ) ≤ j + 2 then
    taylorCoeff (j + 2 - 2 * h) (fun s : ℝ =>
      (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - h) *
        (W' h).diff 1 (expField (s • (B : Link ℤ → Lie N))))
  else 0

/-- The coefficient form of degree `l` at `B = 0` of a function of the finitely supported fields on
`ℤ⁴`: the mixed derivative at `t = 0` of `t ↦ f(Σ_i t_i (X_i at e_i))` (the convention of
`IsBlockAverage`: `f(B) = Σ_l (1/l!) (finCoeff f l)(B, …, B)` for a polynomial `f`). -/
def finCoeff (f : (Link ℤ →₀ Lie N) → ℝ) (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  iteratedFDeriv ℝ l (fun t : Fin l → ℝ => f (∑ i, t i • Finsupp.single (es i) (Xs i))) 0
    fun i => Pi.single i 1

/-- **The limit actions of clause (iv) of p.perturbative** (03:84-85, "The numbers $a_{m,h}$, and the
derivatives of every order of $W_{m,h}$ at the flat field, converge exponentially fast as $m\to\infty$";
in the following form): the local actions `Winf h = W_{∞,h}` (`0 ≤ h ≤ q`,
with the constants `c`, `C_j` of part (i) of d.admissible, as the `W_{m,h}`) and the numbers
`ainf h = a_{∞,h}` are limits of the actions `W m h` and the numbers `a m h` at an exponential rate:
there are `c' > 0` and `ν > 0` with `|a_{m,h} - a_{∞,h}| ≤ C e^{-c'm}` for `1 ≤ h ≤ q` and
`‖D^l W_{m,h}(1) - D^l W_{∞,h}(1)‖_ν ≤ C(l) e^{-c'm}` for every `l ≥ 1` (`D^lW(1)` is M1 `coverForm`,
the norm M1 `Form.wnorm`). The `a_{∞,h}` are determined by the `a_{m,h}`; of the `W_{∞,h}` the predicate
determines only the derivatives at the flat field (03:85-87, "only the derivatives at the flat field which
enter in (iii) are determined"; 08:395), not their values at other fields.
Statements of Section 11 and Appendix B name `W_{∞,0}`, `W_{∞,1}`, `W_{∞,2}`, `a_{∞,1}`, `a_{∞,2}` through
this predicate; one which reads `W_{∞,h}` away from the flat field quantifies over all actions it allows. -/
def IsLimitActions {q : ℕ} (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c Cj)
    (Winf : Fin (q + 1) → LocalAction N c Cj) (ainf : ℕ → ℝ) : Prop :=
  ∃ c' ν : ℝ, 0 < c' ∧ 0 < ν ∧
    (∃ C : ℝ, ∀ m h, 1 ≤ h → h ≤ q → |a m h - ainf h| ≤ C * Real.exp (-(c' * m))) ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), ∃ C : ℝ, ∀ m (h : Fin (q + 1)),
      Form.wnorm ν (coverForm (W m h).a l hl - coverForm (Winf h).a l hl) ≤
        ENNReal.ofReal (C * Real.exp (-(c' * m)))

/-- **Proposition p.perturbative, (i)-(iv)** (03:74-88), as a property of numbers `a m h`
(`1 ≤ h ≤ q`) and local actions `W m h` (`0 ≤ h ≤ q`) with common constants `c`, `C_j` of part (i) of
d.admissible, for `q ≥ 1` (03:76, "Let $q\ge1$"):
(i) `W_{0,0}` is Wilson's action and the other `W_{0,h}` vanish;
(ii) the second derivative of `W_{m,0}` at the flat field is `K_m` on each component (M1 `Kseq`), its
Maxwell coefficient is one, and that of `W_{m,h}`, `h ≥ 1`, is zero;
(iii) the coefficients of the block average with parameter `β` of `Σ_h β^{1-h}W_{m,h}` up to the order
`β^{-q-1/2}` (`j ≤ 2q+1`) are those of `Σ_h (β')^{1-h} W_{m+1,h}(exp(β^{-1/2}B))`: the coefficient forms
`P_{j,l}` of the block average are those of `reproducedCoeff` (`finCoeff`);
(iv) the bounds of part (ii) of d.admissible for `K_m` with a constant independent of `m` (those of
part (i) for the `W_{m,h}` are the common constants of the type), and local actions `W_{∞,h}` and
numbers `a_{∞,h}` which are their limits at an exponential rate (`IsLimitActions`).
That the `a_{m,h}` are unique and do not depend on `q` (03:87) is a statement of the paper, not part of
this property. -/
def IsPerturbativeFlow (K : Construction N ε) (q : ℕ) (a : ℕ → ℕ → ℝ)
    (W : ℕ → Fin (q + 1) → LocalAction N c Cj) : Prop :=
  1 ≤ q ∧
  -- (i)
  (∀ U V : Field ℤ (SU N), FinDiff U V → (W 0 0).diff U V = wilsonDiff U V) ∧
  (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → ∀ U V : Field ℤ (SU N), FinDiff U V → (W 0 h).diff U V = 0) ∧
  -- (ii)
  (∀ m, (∀ e e' X Y, (W m 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y) ∧
    (W m 0).HasMaxwell 1 ∧ ∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → (W m h).HasMaxwell 0) ∧
  -- (iii)
  (∀ m, ∃ P : ℕ → (l : ℕ) → Form N l, IsBlockAverage K (W m) P ∧
    ∀ j, j ≤ 2 * q + 1 → ∀ (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      P j l es Xs = finCoeff (reproducedCoeff (a m) (W (m + 1)) j) l es Xs) ∧
  -- (iv)
  (∃ C : ℝ, ∀ m, SecondDerivBounds (W m 0).toLocalTerms C) ∧
  ∃ (Winf : Fin (q + 1) → LocalAction N c Cj) (ainf : ℕ → ℝ), IsLimitActions a W Winf ainf

/-- `s_m = -Σ_{i<m} (a_{i,1} + κ log b)` (03:103-107; 01:153, "Let $s_m$ and~$s'_m$ be minus the sums over
the steps before~$m$ of the differences of the first two coefficients of the flow from their limits"),
for the numbers `a_{m,h}` of p.perturbative with `q ≥ 2` (statements assert `IsPerturbativeFlow`). -/
def sSeq (N b : ℕ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  -∑ i ∈ Finset.range m, (a i 1 + kappa N * Real.log b)

/-- `s'_m = -Σ_{i<m} (a_{i,2} + (51/121) κ² log b)` (03:103-107), under the conditions of `sSeq`. -/
def sSeq' (N b : ℕ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  -∑ i ∈ Finset.range m, (a i 2 + 51 / 121 * kappa N ^ 2 * Real.log b)

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `y_m = β_m + s_m + s'_m/β_m` ((e.ym) 04:253-258), for the numbers `a_{m,h}` of p.perturbative. The
paper's number when `U_m` is defined (`F.Def m`, so that `β_m` is a number of the history, `β_m ≥ 3`). -/
def ySeq (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  F.βs m + sSeq N K.b a m + sSeq' N K.b a m / F.βs m

end Flow

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Paper/Defs/Coupling.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

/-- **The domain of the linear model** at every scale (Lemma l.km, 06:208-220; its M1 forms
Statements/Kernels.lean, `KmStrip` (4.12) and `Legendre` (4.4)): for every `m` the form `K_m` (M1 `Kseq`)
is in the class (e.class) with some `0 < η ≤ 1` and rate `ν > 0` (M1 `InClass`: symmetric, invariant
under the translations, `‖K_m‖_ν ≤ η⁻¹`, `η‖curl A‖² ≤ ⟨A,K_mA⟩ ≤ η⁻¹‖curl A‖²`); its rows are summable
(so that the periodic kernel `K_m^{Λ_m}`, M1 `perKern`, a `tsum`, is the paper's sum over the periodic
images, 01:174); the entries of its transverse inverse `C_m(k)` (M1 `Kern.transInv`) are integrable on
`[-π,π]⁴` (so that the Fourier integrals of `covKernel`, read by `σ_m` and `quadCov`, are the paper's);
and for `k ≠ 0` in `[-π,π]⁴` (where `h(k) ≠ 0`) `C_m(k)` vanishes on `h(k)` and inverts `K̂_m(k)` on its
complement, `C_m K̂_m = K̂_m C_m = Π` (06:31, "the matrix which vanishes on~$h(k)$ and inverts $\hat K(k)$
on its complement"), so that M1's formula is the paper's transverse inverse. The paper proves all of
it (l.km(i), (ii); the transverse inverse and (e.legendre), 06:31-35). Statements reading `perKern` of
`K_m` (`Flow.Ktransported`), `σ_m`, the covariance `C_m` or `quadCov` assert it.
-/
def Construction.KmDomain (K : Construction N ε) : Prop :=
  ∀ m : ℕ,
    (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (Kseq K.params m)) ∧
    (∀ e : Link ℤ, Summable (Kseq K.params m e)) ∧
    (∀ i i' : Dir, MeasureTheory.IntegrableOn (fun k => (Kseq K.params m).transInv k i i') kbox) ∧
    ∀ k ∈ kbox, k ≠ 0 →
      Matrix.mulVec ((Kseq K.params m).transInv k) (hvec k) = 0 ∧
      (Kseq K.params m).transInv k * (Kseq K.params m).symbolK k = piK k ∧
      (Kseq K.params m).symbolK k * (Kseq K.params m).transInv k = piK k

/-- `σ_m² = (N²-1)/2 · E[(curl A)(p)²]²` ((e.sigma) 05:125-128), with `E[(curl A)(p)²] = γ_m(0)` for the
real centred Gaussian field with energy `½⟨A, K_m A⟩` (covariance the transverse inverse `C_m`; M1
`gammaM`), `p` the plaquette at the origin in the plane of `e_1`, `e_2`. -/
def Construction.sigmaSq (K : Construction N ε) (m : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / 2 * gammaM K.params m 0 ^ 2

/-- `σ_m = (σ_m²)^{1/2}` ((e.normalising) 05:118), the paper's number under `KmDomain`; the paper proves
`σ_m > 0` (01:126, 05:120), which every statement dividing by it asserts. -/
def Construction.sigma (K : Construction N ε) (m : ℕ) : ℝ := Real.sqrt (K.sigmaSq m)

/-- The function on the torus of side `L`: `F` evaluated at the periodic extension of the field
(01:213, "evaluated at the periodic extension of the field"). -/
def torusObs (L : ℕ+) (F : Field ℤ (SU N) → ℝ) (U : Field (Torus L) (SU N)) : ℝ := F (periodic L U)

/-- The gradient `∂F` of a function on the torus, as a vector field. -/
def gradField {L : ℕ+} (F : Field (Torus L) (SU N) → ℝ) :
    Field (Torus L) (SU N) → Field (Torus L) (Lie N) :=
  fun U e => lieGrad F U e

/-- The coefficients `D²F(1)[u_a at e, u_b at f]` of the second derivative at the flat field of a
function of the links of the finite set `X` (Core `derivX`), `0` off `X`. -/
def quadCoeff (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (e f : Link ℤ) (a b : LieIdx N) : ℝ :=
  if he : e ∈ X then if hf : f ∈ X then
    derivX F X 1 2 ![Pi.single ⟨e, he⟩ (lieBasis N a), Pi.single ⟨f, hf⟩ (lieBasis N b)]
  else 0 else 0

/-- `Cov[½D²F(1)[A,A], ½D²F'(1)[A,A]]` for the Gaussian field `A` whose components in the basis are
independent with the covariance `C_m` (the linear model with coefficient one at the scale `ℓ_m`;
01:217, "The number $v_{m,0}$ is the covariance of the quadratic parts of $F$ and~$F'$"; (e.covleading)
05:17-20): by Wick's rule `½ Σ P(α,β) C(β,γ) P'(γ,δ) C(δ,α)`, with `C((e,a),(f,b)) = δ_{ab} C_m(e,f)`,
the sums over the links of the finite sets `X`, `X'` on which `F`, `F'` depend (the paper's number when
`F`, `F'` depend only on the links of `X`, `X'`; links of `X` on which `F` does not depend have zero
coefficients), and when `C_m` is the paper's covariance (`KmDomain`, which statements reading `quadCov`
assert). The quadratic parts vanish on gradients (01:217), so the covariance does not depend on the
gradient part of `A`. -/
def Construction.quadCov (K : Construction N ε) (m : ℕ) (F F' : Field ℤ (SU N) → ℝ)
    (X X' : Finset (Link ℤ)) : ℝ :=
  (1 / 2) * ∑ e ∈ X, ∑ f ∈ X, ∑ g ∈ X', ∑ h ∈ X', ∑ a : LieIdx N, ∑ b : LieIdx N,
    quadCoeff F X e f a b * covKernel (Kseq K.params m).transInv f g *
      quadCoeff F' X' g h b a * covKernel (Kseq K.params m).transInv h e

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `1/g_m = σ_m cgm_{*,m}^{1/2} + c_m + c'_m/(σ_m cgm_{*,m}^{1/2})` ((e.gm) 01:133-136), for sequences
`c_m`, `c'_m`. The paper's number when `0 < σ_m` and `0 < cgm_{*,m} < ⊤` (then `cgm_{*,m}` is real and
positive), which every statement reading it asserts. -/
def gInv (cs cs' : ℕ → ℝ) (m : ℕ) (hm : F.Def m) : ℝ :=
  K.sigma m * Real.sqrt (F.cgmStar m hm).toReal + cs m +
    cs' m / (K.sigma m * Real.sqrt (F.cgmStar m hm).toReal)

/-- The coupling `g_m` at scale `ℓ_m` (01:133-136), under the conditions of `gInv` and `1/g_m > 0` (the
paper's coupling is positive, 05:158), which every statement reading it asserts. -/
def gm (cs cs' : ℕ → ℝ) (m : ℕ) (hm : F.Def m) : ℝ := 1 / F.gInv cs cs' m hm

end Flow

/-- `c_m`, `c'_m` are the normalising numbers of Section 1 (01:138-141, "The numbers $c_m$ and~$c'_m$
are the only ones for which, for each fixed~$m$, as $\beta\to\infty$ and uniformly in the allowed
sides~$L$, $1/g_m=\beta-m\kappa\log b-\frac{51}{121}\frac{m\kappa^2\log b}\beta+O_m(\beta^{-2})$"), for
the exit data `δ`, `j`, in the paper's setting: `(δ, j)` are exit data (`ExitSetting` for some `β̄`), and
for every `m` there are `C` and `β₀` such that for every `β ≥ β₀`, the exit level `M ≥ m`, every allowed
side and every history, `U_m` is defined, its law is a law of the subsection s.hs, `0 < σ_m`,
`0 < cgm_{*,m} < ⊤` (the domain of (e.gm)), and the bound holds (uniformly also in the histories, which
the paper does not name because the bound holds for all of them); `σ_m` is read under `KmDomain`. The
uniqueness ("the only ones") is a statement of the paper (05:186-190), not part of this property. -/
def Construction.IsNormalising (K : Construction N ε) (δ : ℝ) (j : ℕ) (cs cs' : ℕ → ℝ) : Prop :=
  (∃ βbar : ℝ, K.ExitSetting δ j βbar) ∧ K.KmDomain ∧
  ∀ m : ℕ, ∃ C β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M → m ≤ M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hm : F.Def m,
      (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
      |F.gInv cs cs' m hm - (β - m * kappa N * Real.log K.b -
        51 / 121 * (m * kappa N ^ 2 * Real.log K.b) / β)| ≤ C * β ^ (-2 : ℤ)

/-- The numbers `σ_m`, `c_m` and `c'_m` converge as `m → ∞` (01:142, "The numbers $\sigma_m$, $c_m$ and
$c'_m$ depend only on $N$, on the block average and on~$m$, they converge as $m\to\infty$"), with
`σ_m` read under `KmDomain`. -/
def Construction.CouplingNumbersConverge (K : Construction N ε) (cs cs' : ℕ → ℝ) : Prop :=
  K.KmDomain ∧ (∃ s : ℝ, Filter.Tendsto K.sigma Filter.atTop (nhds s)) ∧
  (∃ c : ℝ, Filter.Tendsto cs Filter.atTop (nhds c)) ∧
  ∃ c' : ℝ, Filter.Tendsto cs' Filter.atTop (nhds c')

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Paper/Defs/Main.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

namespace Construction

variable (K : Construction N ε)

/-- **Corollary c.exit** (04:269-278) for its constant `C`, the floor `β_**` and the exit data `δ`, `j`,
`β̄`, with the bounds of its proof which the main theorems use ((e.hM) 04:318-321 and `β_M ≤ 2h_M`,
Step 2, 04:307): the setting holds, `C > 0`, and for every `β ≥ β̄`, the exit
level `M`, every allowed side and every history, with `h_M = β_* + κ(n - M) log b`:
`κ log(1/δ) ≤ h_M < κ log(1/δ) + 2κ log b`; `h_M/2 ≤ β_M ≤ 2h_M`; the floor `β_M ≥ β_{**}` (04:273,
"such that $\beta_M\ge\beta_{**}$"); the field `U_m` is defined for every `m ≤ M + β_M/C` (04:273);
and at these `m`, for the numbers `a_{m,h}` of every perturbative flow with `q ≥ 2` (p.perturbative;
they are determined by it, 03:87), `y_m > 0` (04:258, "$\beta_m/2\le y_m\le2\beta_m$"; so that `log y_m`
and `C/y_m` are the paper's) and (e.clock) `|Φ(y_m) - Φ(β) + mκ log b| ≤ C/y_m` (04:274-277,
`Φ = exitPhi`).
The constant `C` and the floor are parameters, so that c.exit as printed, "There is~$C$ …
such that for every~$\beta_{**}$ there are … $\delta$, $L_1$ and~$\bar\beta$" (04:271), is the node
`∃ C, 0 < C ∧ ∀ β_**, ∃ δ j β̄, ExitAt C β_** δ j β̄`, with `C` before `β_**` (04:364-366 uses that `C`
does not depend on `δ`), and the joint statement `CoreMain` asserts `∃ C β_**, ExitAt C β_** δ j β̄`
for its shared exit data (there the floor adds nothing to `β_M ≥ h_M/2 ≥ ½ κ log(1/δ)`). -/
def ExitAt (C βss δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ 0 < C ∧
  ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M →
      (kappa N * Real.log (1 / δ) ≤ hseq N K.b K.βstar F.n M ∧
        hseq N K.b K.βstar F.n M < kappa N * Real.log (1 / δ) + 2 * kappa N * Real.log K.b) ∧
      hseq N K.b K.βstar F.n M / 2 ≤ F.βs M ∧ F.βs M ≤ 2 * hseq N K.b K.βstar F.n M ∧
      βss ≤ F.βs M ∧
      (∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C → F.Def m) ∧
      ∀ (q : ℕ) (c' : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c' Cj),
        2 ≤ q → IsPerturbativeFlow K q a W → ∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C →
          0 < F.ySeq a m ∧
          |exitPhi N (F.ySeq a m) - (exitPhi N β - m * kappa N * Real.log K.b)| ≤ C / F.ySeq a m

/-- **Theorem t.xi** (01:25-31) for the exit data: the setting holds, and there is `c > 0` such that for
every `β ≥ β̄`, the exit level `M` and every infinite-volume limit along the sides `L₁ ℓ_M`,
`ξ(β) ≥ c β^{-51/121} exp(12π²β/(11N²))`. -/
def TheoremAAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideA j M) μ →
      ENNReal.ofReal (c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)) ≤
        correlationLength μ

/-- The conditions under which the coarse-grained objects of the levels `0, …, M` are the paper's
(01:72-79, 02:110, 02:162-169, 02:200-219), for levels which are defined (`hdef`; 01:110, "Then the
observations up to this scale are defined"): the law `μ_m` of `U_m` is a law of the subsection s.hs
(`IsHSLaw`: the paper's `𝔡(μ_m)`, `H_m` and least energies), and for `0 < m` the transition energy
`τ_{0,m}` is regular with conditional laws `μ^{(0)}_V` of the subsection (`Flow.TransRegular`), so that
`cgm_m` is the paper's minimum. The paper proves both (02:162, 02:186, 02:219; `H_m` is smooth). -/
def ObservedUpTo (F : Flow K) (M : ℕ) (hdef : ∀ m, m ≤ M → F.Def m) : Prop :=
  ∀ m (hM : m ≤ M), IsHSLaw (F.law m (hdef m hM)) ∧ ∀ h : 0 < m, F.TransRegular 0 m (hdef m hM) h

/-- The domain of the coupling `g_m` (e.gm) at the levels `0, …, M` (01:133-136): `0 < σ_m`,
`0 < cgm_{*,m} < ⊤` (so `cgm_{*,m}` is a positive real) and `1/g_m > 0`. The paper proves all three
(01:126; 01:124 with l.hs; 05:158, "$\beta_m/2\le g_m^{-1}\le2\beta_m$ for $m\le M$"). -/
def CouplingDomain (F : Flow K) (M : ℕ) (hdef : ∀ m, m ≤ M → F.Def m) (cs cs' : ℕ → ℝ) : Prop :=
  ∀ m (hM : m ≤ M), 0 < K.sigma m ∧ 0 < F.cgmStar m (hdef m hM) ∧ F.cgmStar m (hdef m hM) < ⊤ ∧
    0 < F.gInv cs cs' m (hdef m hM)

/-- **Theorem t.maxwellflow** (01:108-114): the setting holds, and there are `c > 0` and `C > 0` such that
for every `β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations up to the
scale `ℓ_M` are defined (`hdef`, with `ObservedUpTo`), `ā_0 = β`, `ā` decreases to `ā_M ∈ [3, C]`, and
for every `m < M`
`|ā_{m+1} - ā_m + κ log b + (51/121) κ² log b / ā_m| ≤ C(ā_m^{-2} + e^{-cm})`. -/
def MaxwellFlowAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ F.abar 0 (hdef 0 (Nat.zero_le M)) = β ∧
      3 ≤ F.abar M (hdef M le_rfl) ∧ F.abar M (hdef M le_rfl) ≤ C ∧
      ∀ m (hm : m < M),
        F.abar (m + 1) (hdef (m + 1) hm) < F.abar m (hdef m hm.le) ∧
        |F.abar (m + 1) (hdef (m + 1) hm) - F.abar m (hdef m hm.le) + kappa N * Real.log K.b +
            51 / 121 * kappa N ^ 2 * Real.log K.b / F.abar m (hdef m hm.le)| ≤
          C * (F.abar m (hdef m hm.le) ^ (-2 : ℤ) + Real.exp (-(c * m)))

/-- **Theorem t.flow** (01:144-151) for the normalising sequences `c_m`, `c'_m`: the setting holds, `c_m`,
`c'_m` are the normalising numbers (`IsNormalising`, 01:138-142), and there is `C > 0` such that for every
`β ≥ β̄`, the exit level `M`, every allowed side and every history,
the observations up to `ℓ_M` are defined (`ObservedUpTo`), the couplings `g_m`, `m ≤ M`, are defined
(`CouplingDomain`), `|g_0⁻¹ - β| ≤ Cβ^{-2}` and for every `m < M`
`|g_{m+1}⁻¹ - g_m⁻¹ + κ log b + (51/121) κ² log b g_m| ≤ C g_m²`. -/
def FlowAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      |F.gInv cs cs' 0 (hdef 0 (Nat.zero_le M)) - β| ≤ C * β ^ (-2 : ℤ) ∧
      ∀ m (hm : m < M),
        |F.gInv cs cs' (m + 1) (hdef (m + 1) hm) - F.gInv cs cs' m (hdef m hm.le) +
            kappa N * Real.log K.b + 51 / 121 * kappa N ^ 2 * Real.log K.b * F.gm cs cs' m (hdef m hm.le)| ≤
          C * F.gm cs cs' m (hdef m hm.le) ^ 2

/-- **Corollary c.clock** (01:155-162): the setting holds, `c_m`, `c'_m` are the normalising numbers
(`IsNormalising`), and there is `C > 0`, and there are positive numbers `g₋ ≤ g₊`, such that for every
`β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations and the couplings
up to `ℓ_M` are defined, for every `m ≤ M`
`|1/(κ g_m) - (51/121) log(1/g_m) - log(R_e/(δ ℓ_m))| ≤ C g_m`, and `g₋ ≤ g_M ≤ g₊`. -/
def ClockAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∃ C gl gu : ℝ, 0 < C ∧ 0 < gl ∧ gl ≤ gu ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      (∀ m (hM : m ≤ M),
        |1 / (kappa N * F.gm cs cs' m (hdef m hM)) - 51 / 121 * Real.log (1 / F.gm cs cs' m (hdef m hM)) -
            Real.log (exitRadius N δ β / (δ * (K.b : ℝ) ^ m))| ≤ C * F.gm cs cs' m (hdef m hM)) ∧
      gl ≤ F.gm cs cs' M (hdef M le_rfl) ∧ F.gm cs cs' M (hdef M le_rfl) ≤ gu

/-- **Theorem t.typical** (01:176-182): the setting holds, `K_m` is in the domain of the linear model
(`KmDomain`, so that `K_m^{Λ_m}` is the paper's periodic kernel), and there is `c > 0` (depending only on
`N`), and for every `D ≥ 1` there is `C > 0`, such that for every `β ≥ β̄`, the exit level `M`, every
allowed side and every history, the observations up to `ℓ_M` are defined, `ā_m ≥ 3` for `m ≤ M` (the
setting of t.maxwellflow, 01:178), and for `0 ≤ m ≤ M` and every cube `Y = [a, a + s]⁴` of side
`s ≤ min{ā_m^D, L/ℓ_m - 1}` in the torus of `U_m`, the event below is measurable and
`P_m[‖[ā_m⁻¹ cgm_m(U_m) - K_m[U_m]]_Y‖ > C log ā_m/√ā_m] ≤ C exp(-c (log ā_m)²)`, `[·]_Y` the
restriction to the links with both endpoints in `Y` (01:174), the internal links of the cube (13:6),
`internalLinks (torusCube a s)`; for `s = L/ℓ_m - 1` the cube is the whole torus and every link
counts. -/
def TypicalAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.KmDomain ∧
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ (∀ m (hM : m ≤ M), 3 ≤ F.abar m (hdef m hM)) ∧
      ∀ m (hM : m ≤ M) (a : Pt (Torus (F.side m))) (s : ℕ),
        (s : ℝ) ≤ F.abar m (hdef m hM) ^ D → s + 1 ≤ ((F.side m : ℕ+) : ℕ) →
        MeasurableSet {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ∧
        F.law m (hdef m hM) {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ≤
          ENNReal.ofReal (C * Real.exp (-(c * Real.log (F.abar m (hdef m hM)) ^ 2)))

/-- **Theorem t.cubeenergy** (01:194-200): the setting holds, and there are `θ, c, C > 0` such that for
every `β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations up to `ℓ_M` are
defined, and for every `0 ≤ m ≤ M`: `ā_m ≥ 3` (the setting of t.maxwellflow), `2 ≤ ā_m^θ < ½(L/ℓ_m - 1)`,
and for every integer `2 ≤ R ≤ ā_m^θ` (so `2R + 1 < L/ℓ_m`, the domain of `cgm^D_{m,R}`, 01:186) the
least energies are finite and positive and `cR^{-8} ≤ cgm^D_{m,R}/cgm_{*,m} - 1 ≤ CR^{-8}`. -/
def CubeEnergyAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧
      ∀ m (hM : m ≤ M),
        3 ≤ F.abar m (hdef m hM) ∧
        2 ≤ F.abar m (hdef m hM) ^ θ ∧
        F.abar m (hdef m hM) ^ θ < (1 / 2) * (((F.side m : ℕ+) : ℕ) - 1 : ℝ) ∧
        ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ F.abar m (hdef m hM) ^ θ →
          0 < F.cgmStar m (hdef m hM) ∧ F.cgmStar m (hdef m hM) < ⊤ ∧ F.cgmDir m (hdef m hM) R < ⊤ ∧
          c * (R : ℝ) ^ (-8 : ℤ) ≤
            (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ∧
          (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ≤
            C * (R : ℝ) ^ (-8 : ℤ)

/-- **Theorem t.expansion** (01:211-218) for the normalising sequences: the setting holds, `c_m`, `c'_m`
are the normalising numbers (`IsNormalising`, which contains `KmDomain`, so that `quadCov` is read in its
domain), and for every `q`
and all smooth gauge invariant local functions `F`, `F'` (on the finite sets `X`, `X'`) there are
numbers `v_{m,0..q}`, which do not depend on `β` and `L` and converge, with `v_{m,0}` the covariance of
the quadratic parts in the linear model with coefficient one, and `C > 0` such that for every `β ≥ β̄`,
the exit level `M`, every allowed side and every history, the observations and the couplings up to
`ℓ_M` are defined, and for `m ≤ M` the vector field `H_m⁻¹∂F'` exists (Lemma l.hs; unique almost
everywhere) and every such vector field `𝖷` satisfies
`|g_m^{-2} E_m⟨∂F, 𝖷⟩ - Σ_{i≤q} v_{m,i} g_m^i| ≤ C g_m^{q+1}`. -/
def ExpansionAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∀ (q : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    DependsOn F' (X' : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X' → GaugeInv F' →
    ∃ v : ℕ → ℕ → ℝ,
      (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => v m i) Filter.atTop (nhds lim)) ∧
      (∀ m, v m 0 = K.quadCov m F F' X X') ∧
      ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
        ∀ Fl : Flow K, Fl.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → Fl.Def m,
          K.ObservedUpTo Fl M hdef ∧ K.CouplingDomain Fl M hdef cs cs' ∧
          ∀ m (hM : m ≤ M),
            (∃ Xs : Field (Torus (Fl.side m)) (SU N) → Field (Torus (Fl.side m)) (Lie N),
              IsHSInverse (Fl.law m (hdef m hM)) (gradField (torusObs (Fl.side m) F')) Xs) ∧
            ∀ Xs : Field (Torus (Fl.side m)) (SU N) → Field (Torus (Fl.side m)) (Lie N),
              IsHSInverse (Fl.law m (hdef m hM)) (gradField (torusObs (Fl.side m) F')) Xs →
              |Fl.gm cs cs' m (hdef m hM) ^ (-2 : ℤ) *
                  meanGradPair (Fl.law m (hdef m hM)) (torusObs (Fl.side m) F) Xs -
                ∑ i ∈ Finset.range (q + 1), v m i * Fl.gm cs cs' m (hdef m hM) ^ i| ≤
                C * Fl.gm cs cs' m (hdef m hM) ^ (q + 1)

end Construction

/-- **The joint main statement** `J`: there are exit data `δ`, `j`, `β̄` with
`ExitSetting` (clause (0): `n ≤ M + j`, and the conditions which make the histories exist) such that
Corollary c.exit (`ExitAt`, for some constant `C` and floor `β_**`), Theorems A–F and Corollary c.clock
hold for them, B–F and c.clock for the same normalising sequences `c_m`, `c'_m` of Section 1
(01:138-142; each of t.flow, c.clock and t.expansion asserts `IsNormalising`), which converge together
with `σ_m` (01:142). -/
def CoreMain (K : Construction N ε) : Prop :=
  ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitSetting δ j βbar ∧ (∃ C βss : ℝ, K.ExitAt C βss δ j βbar) ∧
    K.TheoremAAt δ j βbar ∧ K.MaxwellFlowAt δ j βbar ∧
    (∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧
      K.FlowAt δ j βbar cs cs' ∧ K.ClockAt δ j βbar cs cs' ∧ K.ExpansionAt δ j βbar cs cs') ∧
    K.TypicalAt δ j βbar ∧ K.CubeEnergyAt δ j βbar

end YMFlowChallenge

end
end
end

/-! ## The theorem -/

namespace YMFlowChallenge

/-- **The main theorems** (Theorems A-F and Corollaries c.clock and c.exit of the paper, the joint statement `CoreMain`
of `lean/YMFlow/Paper/Defs/Main.lean`): the Bridge's root `Bridge.T11.Stmt`
(`bridge/YMFlowBridge/Assembly.lean`: a construction exists for every `N ≥ 2` and `0 < ε ≤ 1/4`), and `CoreMain K`
for every construction `K`. -/
theorem main :
    (∀ N, 2 ≤ N → ∀ ε, 0 < ε → ε ≤ 1/4 → Nonempty (YMFlowChallenge.Construction N ε)) ∧
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), CoreMain K := by
  sorry

end YMFlowChallenge
