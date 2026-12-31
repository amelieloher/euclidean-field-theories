import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Comparator Challenge `M1`

This module states `YMFlowChallenge.rootM1` using Mathlib alone. Its vocabulary is the closure of the declarations
of the project that the statement reaches (143 declarations of 15 files), copied verbatim from the project's sources
by `Comparator/tools/gen_challenge.py`, with the namespace `YMFlow` renamed `YMFlowChallenge` in code (comments are
unchanged, so names in comments are the project's). Each file's declarations sit in their own section, with the
file's `namespace`, `section`, `variable` and `open` commands. One change to the text: the modifier `private` is
dropped (3 declarations), so that no name depends on the file (gen_challenge.py, step 5). Do not edit: regenerate.

The proof is left open here; `Comparator.M1.Solution` supplies it from the project's closed theorem
`YMFlow.M1.Final.MainM1`.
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

/-- The number of steps `n = ⌊(β - β_*)/(κ log b)⌋` of the proof of Theorem M1 (the working note for M1,
display (2) before Statement 3.1), with the floor of Mathlib's natural numbers: it is `0` when
`β - β_* < κ log b`, and the integer floor when `β ≥ β_*`. -/
def Construction.stepsM1 {N : ℕ} {ε : ℝ} (K : Construction N ε) (β : ℝ) : ℕ :=
  ⌊(β - K.βstar) / (kappa N * Real.log K.b)⌋₊

/-- The side unit `L₂ = L₀ bⁿ` of the proof of Theorem M1 (the working note for M1, display (2) before
Statement 3.1). -/
def Construction.sideM1 {N : ℕ} {ε : ℝ} (K : Construction N ε) (β : ℝ) : ℕ+ :=
  ⟨K.L₀ * K.b ^ K.stepsM1 β, Nat.mul_pos K.L₀_pos (Nat.pow_pos (by have := K.three_le_b; omega))⟩

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/M1/Statements/Main.lean` -/

section

section

noncomputable section

open scoped ENNReal

namespace YMFlowChallenge

namespace MainM1

/-- Statement 9.7 (s:main) for `N`, `η` and a construction with tolerance `min{1/4, η/6}`. -/
def Stmt (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))) : Prop :=
  2 ≤ N → 0 < η → η < 1 → ∃ βbar : ℝ, ∀ β : ℝ, βbar ≤ β →
    ∀ μ : MeasureTheory.ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideM1 β) μ →
      ENNReal.ofReal (Real.exp ((1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β)) ≤
        correlationLength μ

end MainM1

end YMFlowChallenge

end
end
end

/-! ## The theorem -/

namespace YMFlowChallenge

/-- **The root of M1** (Statement 9.7 of the working note for M1, `YMFlow.MainM1.Stmt`), for every construction, with the
binders of `YMFlow.M1.Final.MainM1` (`lean/YMFlow/M1/Proofs/All.lean`). -/
theorem rootM1 :
    ∀ (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))), MainM1.Stmt N η K := by
  sorry

end YMFlowChallenge
