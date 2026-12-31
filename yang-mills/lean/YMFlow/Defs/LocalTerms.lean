module

public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symbol

/-!
# The function `W` of part (i) of Definition d.admissible, its second derivative and its symbol

sections/02-construction.tex:48: "$W(U)=\sum_{x\in\Lambda}\sum_Xa_X(\theta_xU)$, where $\theta_xU$ is the field
translated by~$x$ and regarded as a periodic field on~$\Z^4$. The second sum is over the finite sets
$X$ of links of~$\Z^4$, and $a_X$ is a smooth gauge invariant function of the links in~$X$. If $d(X)$
is the diameter of $X\cup\{0\}$, then $\sum_X\exp(c\,d(X))\,\|a_X\|_{C^j}\le C_j$ for every~$j$."
sections/02-construction.tex:50: "The second derivative at the flat field of the function $W$ on fields
on~$\Z^4$ is a quadratic form $\ip A{KA}$".

The family `a_X` is a term of `LocalTerms N c Cj`, a structure which contains the conditions of
part (i) and the positivity of the rate `c` (sections/02-construction.tex:70, "Here $c$, $C$ and $C_j$
are positive constants"): each `a_X` depends only on the links of `X`, is smooth and gauge invariant,
and the weighted sums of the `C^j` norms are at most `C_j`. The sum `W` on a torus (`onTorus`), the
second derivative at the flat field on `ℤ⁴` (`hessian`), its scalar kernel (`kernel`) and the Fourier
symbol of that kernel (`symbol`) are formed only for such families. They contain infinite sums
(`tsum`). Because `c > 0`, these converge absolutely (`Proofs/Convergence.lean`: `summable_onTorus`,
`summable_hessian`, `summable_symbol_row`), so Mathlib's value `0` of a divergent sum never occurs.

On `ℤ⁴`, `W` itself is a formal sum (sections/03-perturbative.tex:10-12: "For fields on~$\Z^4$ we only use the
derivatives of $W$ with respect to given links, of order at least one. These are absolutely convergent
sums."). Only its second derivative at the flat field is defined here.
-/

@[expose] public section

noncomputable section

namespace YMFlow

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

end YMFlow
