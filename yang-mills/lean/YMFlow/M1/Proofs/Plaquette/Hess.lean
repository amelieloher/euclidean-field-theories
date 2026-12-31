module

public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor09

/-!
# Plaquette, helper: the derivatives of a plaquette function at the flat field

`φ = chart (ρ ∘ hol(·) p) X 1 = GG ∘ T`: `φ(0) = 0`, `Dφ(0) = 0` (minimum, `ρ ≥ 0`) and
`D²φ(0)[v,v] = |Sv(Tv)|²` along the line `t ↦ t v` (adapted from the proof of Normal).
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Plaquette

open YMFlow

variable {N : ℕ}

theorem chart_one_zero (hN : N ≠ 0) (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    chart (wilsonCoverTerm (N := N) p) X 1 0 = 0 := by
  have h1 : expMul (extendZero X (0 : X → Lie N)) (1 : Field ℤ (SU N)) = 1 := by
    funext e
    simp only [expMul, extendZero, Pi.zero_apply, dite_eq_ite, ite_self, Lib.SUChart.expSU_zero', one_mul]
  unfold chart wilsonCoverTerm
  rw [h1]
  have h2 : hol (1 : Field ℤ (SU N)) p = 1 := by
    simp [hol]
  rw [h2, Lib.Taylor.rho_one_Plaquette hN]

theorem chart_one_nonneg (p : Plaq ℤ) (X : Finset (Link ℤ)) (a : X → Lie N) :
    0 ≤ chart (wilsonCoverTerm (N := N) p) X 1 a :=
  (rho_mem_Icc _).1

/-- `Dφ(0) = 0`: `0` is a minimum of `φ ≥ 0`. -/
theorem iFD_one_zero (hN : N ≠ 0) (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    iteratedFDeriv ℝ 1 (chart (wilsonCoverTerm (N := N) p) X 1) 0 = 0 := by
  have hmin : IsLocalMin (chart (wilsonCoverTerm (N := N) p) X 1) 0 :=
    Filter.Eventually.of_forall fun a => by
      rw [chart_one_zero hN]; exact chart_one_nonneg p X a
  have hf := hmin.fderiv_eq_zero
  ext v
  rw [iteratedFDeriv_one_apply, hf]
  simp

end YMFlow.M1.Plaquette
