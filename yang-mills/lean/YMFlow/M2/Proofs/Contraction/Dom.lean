module

public import YMFlow.M2.Proofs.Contraction.Pull
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Kernels
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor16

/-!
# t.contraction (copied from M2 Proofs/ThirdStep, l.thirdstep): the expectations `E[D²𝓡_m(J_mB + Z_m)]` (04:185, 10:134-139)

A realization of `Z_m` (M1 Covariance, `j = 1`) with variances `Γ_m(f,f) ≤ C` (M1 Uniform). With it:
the double sum of `gaussDeriv` with `J_m` converges absolutely (by (e.decay) with `R = 0` and the
columns of `J_m`), so `gaussDeriv Γ J B = J^*(gaussDeriv Γ idK (JB))` (`pullC`); and the row norm of
`E[D²𝓡(A + Z)]` is at most `E[‖D²𝓡(A + Z)‖_{f,D}] ≤ E[‖D²𝓡(A + Z)‖²_{f,D}]^{1/2}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

section Gauss

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ}

/-- The inner sum over the terms: `Σ_t gaussDerivTerm(t, e') = Π_s J(e'_s, E_s) gaussDeriv Γ idK (JB) e'`. -/
theorem tsum_gaussDerivTerm_eq (J : Kern) (B : Field ℤ (Lie N)) (E : Fin 2 → Link ℤ)
    (Xs : Fin 2 → Lie N) (e' : Fin 2 → Link ℤ) :
    ∑' t, gaussDerivTerm R Γ J B E Xs t e' =
      (∏ s, J (e' s) (E s)) * R.gaussDeriv Γ Kern.idK (J.act B) e' Xs := by
  unfold WeaklyLocal.gaussDeriv
  rw [Lib.Taylor.tsum_pairs_eq e' _ fun p hp => by simp [Lib.Taylor.gaussDerivTerm_idK, hp], ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  simp only [Lib.Taylor.gaussDerivTerm_idK, if_true]
  rfl

theorem summable_swap {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 2 → Link ℤ} {Xs : Fin 2 → Lie N}
    (hs : GaussDerivSummable R Γ J B E Xs) :
    Summable fun q : (Fin 2 → Link ℤ) × (Pt ℤ × Finset (Link ℤ)) =>
      gaussDerivTerm R Γ J B E Xs q.2 q.1 :=
  (Equiv.prodComm _ _).summable_iff.2 (hs.of_abs (f := fun p : (Pt ℤ × Finset (Link ℤ)) ×
    (Fin 2 → Link ℤ) => gaussDerivTerm R Γ J B E Xs p.1 p.2))

/-- The series of `pullC J (gaussDeriv Γ idK (JB))` converges. -/
theorem summable_pullC_gauss {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 2 → Link ℤ}
    {Xs : Fin 2 → Lie N} (hs : GaussDerivSummable R Γ J B E Xs) :
    Summable fun e' : Fin 2 → Link ℤ =>
      (∏ s, J (e' s) (E s)) * R.gaussDeriv Γ Kern.idK (J.act B) e' Xs := by
  have h := (summable_swap R hs).prod
  simp only [tsum_gaussDerivTerm_eq] at h
  exact h

/-- `gaussDeriv Γ J B = J^*(gaussDeriv Γ idK (JB))` where the double sum converges absolutely. -/
theorem gaussDeriv_eq_pullC {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 2 → Link ℤ} {Xs : Fin 2 → Lie N}
    (hs : GaussDerivSummable R Γ J B E Xs) :
    R.gaussDeriv Γ J B E Xs =
      Lib.OneStep.pullC J (fun es Xs' => R.gaussDeriv Γ Kern.idK (J.act B) es Xs') E Xs := by
  have h1 : ∑' p : (Pt ℤ × Finset (Link ℤ)) × (Fin 2 → Link ℤ), gaussDerivTerm R Γ J B E Xs p.1 p.2 =
      ∑' q : (Fin 2 → Link ℤ) × (Pt ℤ × Finset (Link ℤ)), gaussDerivTerm R Γ J B E Xs q.2 q.1 :=
    ((Equiv.prodComm _ _).tsum_eq (fun p : (Pt ℤ × Finset (Link ℤ)) × (Fin 2 → Link ℤ) =>
      gaussDerivTerm R Γ J B E Xs p.1 p.2)).symm
  unfold Lib.OneStep.pullC
  rw [WeaklyLocal.gaussDeriv, h1, (summable_swap R hs).tsum_prod]
  exact tsum_congr fun e' => tsum_gaussDerivTerm_eq R J B E Xs e'

end Gauss

end YMFlow.M2.Proofs.Contraction
