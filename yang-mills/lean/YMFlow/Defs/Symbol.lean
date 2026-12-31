module

public import YMFlow.Defs.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finsupp.Defs

/-!
# Real kernels on `ℤ⁴`, their quadratic forms, the curl square, `K̂₀`; the scalar part of a form

The Fourier symbol of the kernel of a family `a_X` is `LocalTerms.symbol` (`Defs/LocalTerms.lean`); it
is formed only for families with the bounds of part (i) of Definition d.admissible.

Only what part (ii) of Definition d.admissible needs (sections/02-construction.tex:50-54): "The second
derivative at the flat field of the function $W$ on fields on~$\Z^4$ is a quadratic form
$\ip A{KA}$ with $c\,\|\curl A\|^2\le\ip A{KA}\le C\,\|\curl A\|^2$, $|\hat K(k)-\hat K_0(k)|\le
C|k|^3$, where $\hat K(k)$ is the Fourier symbol of $K$ and $K_0=\curl^*\curl$."
sections/03-perturbative.tex:14: "It acts in the same way on each of the $N^2-1$ components of~$A$, because the
Lie algebra is irreducible under conjugation."
sections/06-linear.tex:19: "A translation invariant operator~$Y$ maps the plane wave $e^{\mathrm ik\cdot x}v$,
with $v\in\mathbb C^4$, to $e^{\mathrm ik\cdot x}\hat Y(k)v$, and $\hat Y$ is its *symbol*. ... The
gradient has the symbol~$h$ with $h_i(k)=e^{\mathrm ik_i}-1$, and ... $\hat K_0=|h|^2-hh^*$."
-/

@[expose] public section

noncomputable section

namespace YMFlow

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

end YMFlow
