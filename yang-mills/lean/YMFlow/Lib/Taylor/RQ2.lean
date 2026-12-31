module

public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.CPolynomialDef
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# The derivatives at `0` of a Taylor coefficient along rays

For a smooth `γ`, `B ↦ taylorCoeff n (s ↦ γ(sB)) = D^nγ(0)[B,…,B]/n!` is a homogeneous polynomial of degree `n`;
its mixed derivative of order `l` at `0` is `D^lγ(0)` if `l = n` and `0` otherwise (`dirDeriv_taylorCoeff`).

Taken from `YMFlow.M3.Proofs.Reproduction.Homog`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.Lib.Taylor

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end General

section Fields

variable {N : ℕ} {L : ℕ+}

/-- The coordinates `t ↦ Σ_i t_i (Y_i at e_i)` of `dirDeriv`, as a continuous linear map. -/
def dirLin {l : ℕ} (es : Fin l → Link (Torus L)) (Ys : Fin l → Lie N) :
    (Fin l → ℝ) →L[ℝ] Field (Torus L) (Lie N) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (atLink (es i) (Ys i))

theorem dirLin_apply {l : ℕ} (es : Fin l → Link (Torus L)) (Ys : Fin l → Lie N) (t : Fin l → ℝ) :
    dirLin es Ys t = ∑ i, t i • atLink (es i) (Ys i) := by
  simp [dirLin]

end Fields

end YMFlow.Lib.Taylor
