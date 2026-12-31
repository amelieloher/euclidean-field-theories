module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import YMFlow.Lib.Gaussian.PJ1
public import YMFlow.Lib.SUChart.SUChart01

/-!
# Plaquette, helper: the symbols `C_m` are good symbols, uniformly in `m` (copied from the proof of LocalFn)

The class (e.class) gives the hypotheses of Statement 4.4 (`legHyp`); with Statement 4.10, the symbols
`C_m` are positive semidefinite, have integrable entries and quadratic form at most `C|h|⁻²|v|²`
(`goodSym_transInv`); the quadratic forms of `covKernel C_m` are nonnegative and bounded (`qform_nonneg`,
`qform_le`), and its Gram matrices are positive semidefinite (`covKernel_psd`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Plaquette

-- from LocalFn/Class.lean

open YMFlow
open scoped ENNReal NNReal

-- from LocalFn/Sand.lean

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

-- from LocalFn/Quad.lean

open YMFlow MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

-- from LocalFn/Good.lean

open YMFlow MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## The Gram matrices of `covKernel` on the links of a finite set -/

theorem gram_psd {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : Lib.SUChart.GoodSym Cq Y)
    (X : Finset (Link ℤ)) :
    (Matrix.of fun e e' : X => covKernel Y (e : Link ℤ) e').PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial]
    exact Lib.SUChart.covKernel_symm hY _ _
  · intro x
    have := Lib.SUChart.qform_nonneg hY (fun e : X => (e : Link ℤ)) x
    have e : star x ⬝ᵥ ((Matrix.of fun e e' : X => covKernel Y (e : Link ℤ) e') *ᵥ x) =
        ∑ i, ∑ j, x i * x j * covKernel Y (i : Link ℤ) j := by
      simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact this

theorem covX_psd {N : ℕ} {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : Lib.SUChart.GoodSym Cq Y)
    (X : Finset (Link ℤ)) : (Lib.Gaussian.covX (N := N) (covKernel Y) X).PosSemidef := by
  classical
  have he : Lib.Gaussian.covX (N := N) (covKernel Y) X =
      Matrix.kroneckerMap (· * ·) (Matrix.of fun e e' : X => covKernel Y (e : Link ℤ) e')
        (1 : Matrix (LieIdx N) (LieIdx N) ℝ) := by
    ext ⟨e, a⟩ ⟨e', b⟩
    by_cases hab : a = b <;> simp [Lib.Gaussian.covX, Matrix.kroneckerMap, Matrix.one_apply, hab]
  rw [he]
  exact (gram_psd hY X).kronecker Matrix.PosSemidef.one

theorem covMat_psd {N : ℕ} {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : Lib.SUChart.GoodSym Cq Y)
    (l : ℕ) (es : Fin l → Link ℤ) : (covMat (N := N) (covKernel Y) es).PosSemidef :=
  covMat_posSemidef _ es (Lib.SUChart.covKernel_psd hY l es)

end YMFlow.M1.Plaquette
