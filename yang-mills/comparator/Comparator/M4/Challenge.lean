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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Partition.Finpartition
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Comparator Challenge `M4`

This module states `YMFlowChallenge.rootM4` using Mathlib alone. Its vocabulary is the closure of the declarations
of the project that the statement reaches (212 declarations of 26 files), copied verbatim from the project's sources
by `Comparator/tools/gen_challenge.py`, with the namespace `YMFlow` renamed `YMFlowChallenge` in code (comments are
unchanged, so names in comments are the project's). Each file's declarations sit in their own section, with the
file's `namespace`, `section`, `variable` and `open` commands. One change to the text: the modifier `private` is
dropped (3 declarations), so that no name depends on the file (gen_challenge.py, step 5). Do not edit: regenerate.

The proof is left open here; `Comparator.M4.Solution` supplies it from the project's closed theorem
`YMFlow.M456.Final.CgmMatrix`.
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

/-! ### From `lean/YMFlow/M1/Defs/Derivs.lean` -/

section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlowChallenge

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The field `X` at the link `e` and `0` elsewhere. -/
def atLink {M : Type} [Zero M] (e : Link R) (X : M) : Field R M := Pi.single e X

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

/-- The energy `H_m` fixed for the level `m`; `H_0` is Wilson's energy (note:143). -/
def energyAt : (m : ℕ) → F.Def m → Field (Torus (F.side m)) (SU N) → ℝ
  | 0, _ => wilsonEnergy _ (F.βs 0)
  | m + 1, hm => F.H m hm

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

/-! ### From `lean/YMFlow/Paper/Defs/HS.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {L : ℕ+}

namespace HS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `e^{𝖷}U`, the field with the links `e^{𝖷_e}U_e` (02:106); Core `expMul` on a lattice. -/
def expMul (A : ι → Lie N) (U : ι → SU N) : ι → SU N := fun e => expSU (A e) * U e

/-- `Hess F(U)(B,B)`, the second derivative of `t ↦ F(e^{tB}U)` at `t = 0` (02:108, "the Hessian
$\Hess F(U)(B,B)$ is the second derivative of $F(e^{tB}U)$ at $t=0$"). The paper's object where
`t ↦ F(e^{tB}U)` is twice differentiable near `0` (`C²` in `Flow.TransRegular`; Wilson's energy is
smooth). -/
def vHess (F : (ι → SU N) → ℝ) (U : ι → SU N) (B : ι → Lie N) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => F (expMul (t • B) U)) 0

/-- `‖B‖² = Σ_e |B_e|²` (02:106). -/
def vNormSq (B : ι → Lie N) : ℝ := ∑ e, ‖B e‖ ^ 2

/-- The pairs of a link and an element of the fixed orthonormal basis of the Lie algebra. -/
abbrev VecIdx (ι : Type) (N : ℕ) : Type := ι × LieIdx N

/-- The vector `u_a` at the link `e`, for `(e, a)`. -/
def basisAt (a : VecIdx ι N) : ι → Lie N := Pi.single a.1 (lieBasis N a.2)

section Laws

variable (μ : Measure (ι → SU N))

end Laws

end HS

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

end HSDefs

/-- The bilinear form of a quadratic form `Q` on vectors, `(Q(B+C) - Q(B) - Q(C))/2` (polarisation; the
paper's bilinear form when `Q` is a quadratic form, as `cgm_m(V)` is). -/
def bilinOf (Q : Field (Torus L) (Lie N) → ℝ) (B C : Field (Torus L) (Lie N)) : ℝ :=
  (Q (B + C) - Q B - Q C) / 2

/-- The matrix of a quadratic form in the basis vectors at links. -/
def formMat (Q : Field (Torus L) (Lie N) → ℝ) : Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => bilinOf Q (basisAt a) (basisAt b)

/-- The operator norm in `ℓ²` (01:174, "$\|\cdot\|$ for the operator norm in~$\ell^2$"). -/
def matOpNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖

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
in a quantitative form): the local actions `Winf h = W_{∞,h}` (`0 ≤ h ≤ q`,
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

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M2/Statements/Common.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

namespace Construction

variable (K : Construction N ε)

end Construction

namespace M2

/-- **A perturbative flow of order `q` with its limits** (Proposition p.perturbative (i)-(iv),
03:74-88; the limits of (iv) named, Step 7 of its proof, 08:390-398; Lemma l.flowseries "is stated for the
actions `W_{m,h}` and `W_{∞,h}` constructed in this proof", 08:400). The constants `c`, `C_j` of part (i)
of d.admissible are fields: every action `W m h` and every limit `Winf h` has them (its type); the bound of
part (ii) for `K_m`, the exponential rates and the constants of (e.alllimits) are those of `isFlow` and
`isLimit`. The numbers `a m h` matter for `1 ≤ h ≤ q` only. Downstream statements quantify over every
`Fd : PertFlow K q` with constants chosen after `Fd` (they may depend on its bounds and rates; M2DA
finding 1: a universal bound depending on `N` and `q` alone is false, since a bump vanishing near the flat
field can be added to an action), and the composition uses one witness of p.perturbative for all of them. -/
structure PertFlow (K : Construction N ε) (q : ℕ) where
  /-- The rate `c` of part (i) of d.admissible for all the actions. -/
  c : ℝ
  /-- The constants `C_j` of part (i) of d.admissible for all the actions. -/
  Cj : ℕ → ℝ
  /-- The numbers `a_{m,h}`, `1 ≤ h ≤ q`. -/
  a : ℕ → ℕ → ℝ
  /-- The actions `W_{m,h}`, `0 ≤ h ≤ q`. -/
  W : ℕ → Fin (q + 1) → LocalAction N c Cj
  /-- The limit actions `W_{∞,h}` (of these only the derivatives at the flat field are determined). -/
  Winf : Fin (q + 1) → LocalAction N c Cj
  /-- The limits `a_{∞,h}`, `1 ≤ h ≤ q`. -/
  ainf : ℕ → ℝ
  /-- (i)-(iv) of p.perturbative. -/
  isFlow : IsPerturbativeFlow K q a W
  /-- The named limits, at an exponential rate (e.alllimits). -/
  isLimit : IsLimitActions a W Winf ainf

end M2

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M456/Statements/Common.lean` -/

section

section

noncomputable section

open MeasureTheory

open scoped ENNReal ContDiff

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

namespace Construction

variable (K : Construction N ε)

end Construction

namespace M456

/-- The block `Q(e,f)` at the links `e`, `f` of a matrix indexed by links and basis elements (13:6, "For a
quadratic form~$Q$ and links $e,f$ we use the norm $|Q(e,f)|$ of its block"; 04:20): a square matrix on the
basis of the Lie algebra. Its norm is `matOpNorm`, the operator norm in the orthonormal basis `lieBasis`, so
that `matOpNorm (blockOf M e f)` is the norm of the bilinear form `(X, Y) ↦ Q(X at e, Y at f)`. -/
def blockOf {L : ℕ+} (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) (e f : Link (Torus L)) :
    Matrix (LieIdx N) (LieIdx N) ℝ :=
  fun a b => M (e, a) (f, b)

/-- The block at `(e,f)` of a form `F` of degree two on `ℤ⁴` acting on the torus of side `L` as a periodic
kernel (04:84, "where $K_m$ and $D^2W_{m,h}(1)$ act on a torus as periodic kernels"; M1 `perKern` for scalar
kernels): `Σ_{f' above f} F(e', f')[u_a, u_b]`, `e'` the standard lift of `e`. The paper's block when the sum
converges absolutely, as it does for the forms `D^2W_{m,h}(1)` of local actions (part (i) of d.admissible). -/
def perFormBlock (L : ℕ+) (F : Form N 2) (e f : Link (Torus L)) : Matrix (LieIdx N) (LieIdx N) ℝ :=
  fun a b => ∑' f' : (projLink L ⁻¹' {f}), F ![liftLink e, f'] ![lieBasis N a, lieBasis N b]

/-- `⟨B, K B⟩ = Σ_{e,f} K^Λ(e,f) ⟨B_e, B_f⟩` for a scalar kernel `K` of `ℤ⁴` acting on the fields of the torus
of side `L` as the periodic kernel (M1 `perKern`; 04:84, 04:91). -/
def torusKForm (L : ℕ+) (Kk : Kern) (B : Field (Torus L) (Lie N)) : ℝ :=
  ∑ e, ∑ f, perKern L L Kk e f * inner ℝ (B e) (B f)

end M456

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M456/Statements/Matrix.lean` -/

section

section

noncomputable section

open scoped ENNReal

namespace YMFlowChallenge

variable {N : ℕ} {ε : ℝ}

namespace M456

namespace CgmMatrix

/-- **c.matrix (i)** (04:90-93): for every `D ≥ 1` and `ε₁ > 0` there is `C` such that for every flow and every
level `m` with `U_m` defined and `β_m ≥ C`, every field `A` on the torus `Λ_m` with `|A| ≤ (log β_m)^D` (at
every link), `V = exp(β_m^{-1/2}A)` and every field `B`:
`|Hess H_m(V)(B,B) - β_m⟨B, K_mB⟩| ≤ Cβ_m^{1/2+ε₁}‖B‖²`, with `K_m` acting on the torus as the periodic kernel
(04:84; `torusKForm`) and `Hess` the second derivative of `t ↦ H_m(e^{tB}V)` (`vHess`). The constant does
not depend on `q` (part (i) does not read it). -/
def Near (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), C ≤ F.βs m →
    ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
    ∀ B : Field (Torus (F.side m)) (Lie N),
      |vHess (F.energyAt m hm) (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A)) B -
          F.βs m * torusKForm (F.side m) (Kseq K.params m) B| ≤
        C * F.βs m ^ ((1 / 2 : ℝ) + ε₁) * vNormSq B

/-- **c.matrix (ii)** (04:94-97): for every `q ≥ 0` and `D ≥ 1` there is `C` such that for every perturbative
flow `Fd` of order `q' ≥ q` (p.perturbative; its forms `D²W_{m,h}(1)`, `h ≤ q`, are determined, 04:117 and
M2 `FlowUnique`), every flow, level `m` with `U_m` defined and link `e` of `Λ_m`:
`Σ_f (1 + |e-f|)^D |(Hess H_m(1) - Σ_{h=0}^q β_m^{1-h} D²W_{m,h}(1))(e,f)| ≤ Cβ_m^{-q}`, with the block norm
(`matOpNorm` of `blockOf`), the torus distance of links (Core `ldist`, as in (e.omission)), the matrix of the
Hessian at the flat field (`formMat`) and the forms of the actions acting as periodic kernels
(`perFormBlock` of M1 `coverForm`). -/
def Flat (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (q' : ℕ) (Fd : M2.PertFlow K q'), q ≤ q' →
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ f, (1 + (ldist e f : ℝ)) ^ D *
          matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
            ∑ h ∈ Finset.univ.filter (fun h : Fin (q' + 1) => (h : ℕ) ≤ q),
              F.βs m ^ (1 - (h : ℝ)) • perFormBlock (F.side m) (coverForm (Fd.W m h).a 2 (by norm_num)) e f) ≤
        C * F.βs m ^ (-(q : ℝ))

/-- **c.matrix (ii) at `q = 0`** (04:98, "For $q=0$ the sum is $\beta_mK_m$, by Proposition
p.perturbative(ii)"): for every `D ≥ 1` there is `C` such that
`Σ_f (1 + |e-f|)^D |(Hess H_m(1) - β_mK_m)(e,f)| ≤ C`, the block of `K_m` at `(e,f)` being `K_m^{Λ_m}(e,f)` times
the identity. The form read by l.localmatrix (13:22, "part (ii) of Corollary c.matrix with $q=0$"). -/
def FlatK (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
    ∑ f, (1 + (ldist e f : ℝ)) ^ D *
        matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
          (F.βs m * perKern (F.side m) (F.side m) (Kseq K.params m) e f) •
            (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤ C

/-- **Corollary 4.3 (c.matrix)** (04:86-100). Clause map:
* "Let $q\ge0$ be an integer, and let $D\ge1$ and $\eps>0$ be real numbers. There is~$C$, depending only on
  these numbers and~$N$" → `∀ q D ε₁, ∃ C` in each part (the parts read `(D, ε₁)` and `(q, D)`; the
  maximum of the constants serves both), before the flow;
* "Let $U_m$ be defined, and let $\Lambda_m$ be its torus" → `∀ F m (hm : F.Def m)`;
* (i) → `Near`; (ii) → `Flat`, for every perturbative flow of order at least `q`; the sentence after (ii)
  → `FlatK`;
* "$K_m$ and $D^2W_{m,h}(1)$ act on a torus as periodic kernels" (04:84) → M1 `perKern`, `perFormBlock`; the
  `K.KmDomain` (l.km) is asserted, so that the periodic kernel of `K_m` is the paper's (as in
  `transportedKern`).
Differences: none in substance; the constant of (i) does not depend on `q`, and that of (ii) not on `ε`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧ Near N ε K ∧ Flat N ε K ∧ FlatK N ε K

end CgmMatrix

end M456

end YMFlowChallenge

end
end
end

/-! ## The theorem -/

namespace YMFlowChallenge

/-- **The root of M4, Corollary 4.3 (c.matrix, the paper, 04-energy.tex:86-100)**
(`YMFlow.M456.CgmMatrix.Stmt`), for every construction `K : Construction N ε`, with the binders of the composed
roots (`YMFlow.M456.Final.CgmMatrix`). -/
theorem rootM4 :
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), M456.CgmMatrix.Stmt N ε K := by
  sorry

end YMFlowChallenge
