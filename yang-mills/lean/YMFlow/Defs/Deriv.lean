module

public import YMFlow.Defs.Field
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Derivatives of functions of the field in the exponential chart

sections/02-construction.tex:60: "Here $D^jE_X$ is the $j$-th derivative of $A\mapsto E_X(\exp(A)U)$ at $A=0$,
and its norm is the largest value of this multilinear form at fields whose components have norm at
most one."
sections/07-large.tex:30: "We read $\|a_X\|_{C^j}$ in part~(i) of Definition~\ref{d.admissible} as the largest of
the norms of $D^ia_X$, $i\le j$, defined as in part~(iii)."

A function of the links of a finite set `X` is differentiated in the variables `a : X → Lie N`,
`a ↦ f(exp(a) U)`, with `a` extended by zero outside `X`. The space `X → Lie N` carries the maximum
of the norms of the components, so the operator norm of Mathlib's `iteratedFDeriv` is "the largest
value of this multilinear form at fields whose components have norm at most one". Mathlib's
derivative is zero where the function is not differentiable; every use below is guarded by a
smoothness clause (`IsCk`, `q_smooth`), so this value is never used.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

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

end YMFlow
