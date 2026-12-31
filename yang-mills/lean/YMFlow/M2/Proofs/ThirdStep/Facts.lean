module
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Kernels
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.OneStep.OneStep02

/-!
# l.thirdstep: linearity, the function (e.onestep) and `Ξ_{m+1}` (10:164-168)

`J.act` and `pullC` are linear where the series converge; the row norm of the third derivative of
(e.onestep) at a field of the ball is at most `‖·‖_D` (t.contraction (iii)); and, with
`ϑ = (β_m/β_{m+1})^{1/2}`, `D³𝓡_{m+1}(B) = ϑ³(D³𝒳(ϑB) + E[D³𝓡_m(ϑJ_mB + Z_m)])`, so that
`Ξ_{m+1}(B) = ϑ³D³𝒳(ϑB) + ϑ³J^*(E[D³𝓡_m(ϑJB+Z)] - E[D³𝓡_m(JB+Z)]) + (ϑ³-1)J^*E[D³𝓡_m(JB+Z)]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem act_smul (J : Kern) (t : ℝ) (B : Field ℤ (Lie N)) : J.act (t • B) = t • J.act B := by
  funext e
  simp only [Kern.act, Pi.smul_apply]
  simp_rw [smul_comm (J e _) t]
  exact tsum_const_smul'' t

theorem act_sub (J : Kern) {B B' : Field ℤ (Lie N)} (h1 : ∀ f, Summable fun g => J f g • B g)
    (h2 : ∀ f, Summable fun g => J f g • B' g) : J.act B - J.act B' = J.act (B - B') := by
  funext f
  simp only [Kern.act, Pi.sub_apply, smul_sub]
  exact ((h1 f).tsum_sub (h2 f)).symm

theorem pullC_sub (J : Kern) {d1 d2 : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (E : Fin 3 → Link ℤ)
    (Xs : Fin 3 → Lie N)
    (h1 : Summable fun e' : Fin 3 → Link ℤ => (∏ s, J (e' s) (E s)) * d1 e' Xs)
    (h2 : Summable fun e' : Fin 3 → Link ℤ => (∏ s, J (e' s) (E s)) * d2 e' Xs) :
    Lib.OneStep.pullC J d1 E Xs - Lib.OneStep.pullC J d2 E Xs = Lib.OneStep.pullC J (fun es Xs' => d1 es Xs' - d2 es Xs') E Xs := by
  unfold Lib.OneStep.pullC
  rw [← h1.tsum_sub h2]
  exact tsum_congr fun e' => by ring

theorem fieldSup_le_ofReal {A : Field ℤ (Lie N)} (S : Set (Link ℤ)) {x : ℝ} (h : ∀ f, ‖A f‖ ≤ x) :
    fieldSup A S ≤ ENNReal.ofReal x :=
  iSup₂_le fun f _ => by
    show ‖A f‖ₑ ≤ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h f)

/-- The row norm of `D³𝒳(A)` at a field of the ball is at most `‖𝒳‖_D`. -/
theorem row_le_onestepNorm (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (D : ℝ) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log βm ^ D)
    (e : Link ℤ) :
    coefRowNorm (l' := 2) (fun es Xs => onestepDeriv p m lam R0 R1 A es Xs) e D ≤
      onestepNorm p m lam R0 R1 D := by
  unfold onestepNorm normDOf
  refine le_iSup₂_of_le 2 (by simp) (le_iSup₂_of_le A hA (le_iSup_of_le e ?_))
  exact le_rfl

/-- `D³𝓡_{m+1}(B) = ϑ³(D³𝒳(ϑB) + E[D³𝓡_m(J_m(ϑB) + Z_m)])` (10:164). -/
theorem deriv_eq_onestep (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) {t : ℝ} (h1 : (βm1 / βm) ^ (1 / 2 : ℝ) * t = 1)
    (h3 : (βm1 / βm) ^ (((3 : ℕ) : ℝ) / 2) * t ^ 3 = 1) (B : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    R1.deriv B es Xs = t ^ 3 * (onestepDeriv p m lam R0 R1 (t • B) es Xs +
      R0.gaussDeriv (Gseq p m) (Jseq p m) (t • B) es Xs) := by
  have hq : quadDeriv (Kseq p (m + 1)) (t • B) 3 es Xs = 0 := rfl
  have hB : (βm1 / βm) ^ (1 / 2 : ℝ) • t • B = B := by rw [smul_smul, h1, one_smul]
  unfold onestepDeriv
  rw [hq, hB]
  linear_combination (-(R1.deriv B es Xs)) * h3

section Xi

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)}

/-- The decomposition of `Ξ_{m+1}(B)` (10:166-167). -/
theorem xi_eq (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (hZ : IsCentredGaussianField P Z (scalarCov (Gseq p m))) {c C : ℝ}
    (hdec : HasDecayOf R0.a βm c C) {SC : ℝ≥0∞} (hSC : SC ≠ ⊤)
    (hcol : ∀ e, ∑' f, ENNReal.ofReal |Jseq p m f e| ≤ SC) {t : ℝ}
    (h1 : (βm1 / βm) ^ (1 / 2 : ℝ) * t = 1) (h3 : (βm1 / βm) ^ (((3 : ℕ) : ℝ) / 2) * t ^ 3 = 1)
    (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    XiDeriv p m R0 R1 B es Xs = t ^ 3 * onestepDeriv p m lam R0 R1 (t • B) es Xs +
      t ^ 3 * Lib.OneStep.pullC (Jseq p m) (fun es' Xs' =>
        R0.gaussDeriv (Gseq p m) Kern.idK (t • (Jseq p m).act B) es' Xs' -
          R0.gaussDeriv (Gseq p m) Kern.idK ((Jseq p m).act B) es' Xs') es Xs +
      (t ^ 3 - 1) * Lib.OneStep.pullC (Jseq p m)
        (fun es' Xs' => R0.gaussDeriv (Gseq p m) Kern.idK ((Jseq p m).act B) es' Xs') es Xs := by
  have hs : ∀ B' : Field ℤ (Lie N), GaussDerivSummable R0 (Gseq p m) (Jseq p m) B' es Xs := fun B' =>
    Lib.Gaussian.gaussDerivSummable_of R0 hZ hdec hSC hcol B' es Xs
  unfold XiDeriv
  rw [deriv_eq_onestep p m lam R0 R1 h1 h3 B es Xs, Lib.Gaussian.gaussDeriv_eq_pullC R0 (hs (t • B)),
    Lib.Gaussian.gaussDeriv_eq_pullC R0 (hs B), act_smul, ← pullC_sub _ es Xs]
  · ring
  · have := Lib.Gaussian.summable_pullC_gauss R0 (hs (t • B))
    rwa [act_smul] at this
  · exact Lib.Gaussian.summable_pullC_gauss R0 (hs B)

end Xi

end YMFlow.M2.Proofs.ThirdStep
