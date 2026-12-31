module

public import YMFlow.M2.Proofs.HSEquation.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Energy
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Event
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import YMFlow.M2.Proofs.HSEquation.Alg
public import YMFlow.M2.Statements.Contraction
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Taylor.Taylor38

/-!
# HSEquation, helper: the function `P = Σ_{j=1}^n s^jY_j + 𝓡`

`P` is continuous in the pair of fields and `C¹` in the fine field (`Y_j` is smooth, `𝓡` is `C¹`), its
coordinate gradients are jointly Borel, and at `|A|, |B| ≤ ρ`, `|∂_{e'}P| ≤ n C_Y (1 + ρ)^{n+2} + M_R` when
`|∂_{e'}𝓡| ≤ M_R` (`ly_bound`, `0 ≤ s ≤ 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open YMFlow MeasureTheory

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- `P(A,B) = Σ_{j=1}^n s^jY_j(A,B) + 𝓡(A)`. -/
def Pfun (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) {Lf Lc : ℕ+}
    (n : ℕ) (s : ℝ) (R : Field (Torus Lf) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, s ^ j * torusYj K W H j A B + R A

variable {K : Construction N ε} {Lf Lc : ℕ+}

theorem continuous_Pfun (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (n : ℕ) (s : ℝ) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : Continuous R) :
    Continuous fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => Pfun K W H n s R p.1 p.2 := by
  unfold Pfun
  exact (continuous_finsetSum _ fun j _ => continuous_const.mul
    (Lib.Taylor.contDiff_Yj_pair K H hc W hb j).continuous).add (hR.comp continuous_fst)

theorem contDiff_Yj_A (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    ContDiff ℝ 1 fun A : Field (Torus Lf) (Lie N) => torusYj K W H j A B :=
  ((Lib.Taylor.contDiff_Yj_pair K H hc W hb j).comp (contDiff_id.prodMk contDiff_const)).of_le le_top

theorem contDiff_Pfun (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (n : ℕ) (s : ℝ) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 1 R)
    (B : Field (Torus Lc) (Lie N)) : ContDiff ℝ 1 fun A => Pfun K W H n s R A B := by
  unfold Pfun
  exact (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_Yj_A H hc W hb j B)).add hR

theorem measurable_coordGrad_Pfun (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (n : ℕ) (s : ℝ) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 1 R)
    (e' : Link (Torus Lf)) :
    Measurable fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      coordGrad (fun A' => Pfun K W H n s R A' p.2) p.1 e' :=
  Lib.Misc.measurable_coordGrad_of' (fun B A => Pfun K W H n s R A B)
    (continuous_Pfun H hc W hb n s hR.continuous).measurable e' fun B A =>
      ((contDiff_Pfun H hc W hb n s hR B).comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero 0

/-- **The a priori bound of `∂_{e'}P`.** -/
theorem norm_coordGrad_Pfun_le (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 1 R) {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hCY : ∀ (e' : Link (Torus Lf)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (j : ℕ),
      j ≤ n → ∀ L : Lie N →L[ℝ] ℝ, HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B) L 0 →
        ∀ Z, |L Z| ≤ CY * (1 + ‖((A, B) : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N))‖) ^ (n + 2) * ‖Z‖)
    {MR ρ : ℝ} (hMR : 0 ≤ MR) (hρ : 0 ≤ ρ) {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    (hAρ : ∀ e, ‖A e‖ ≤ ρ) (hBρ : ∀ f, ‖B f‖ ≤ ρ) (e' : Link (Torus Lf))
    (hRb : ∀ Z, |fderiv ℝ (fun Y => R (A + atLink e' Y)) 0 Z| ≤ MR * ‖Z‖) :
    ‖coordGrad (fun A' => Pfun K W H n s R A' B) A e'‖ ≤ n * (CY * (1 + ρ) ^ (n + 2)) + MR := by
  have hAB : ‖((A, B) : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N))‖ ≤ ρ := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg hρ).2 hAρ) ((pi_norm_le_iff_of_nonneg hρ).2 hBρ)
  have hpow : (1 + ‖((A, B) : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N))‖) ^ (n + 2) ≤
      (1 + ρ) ^ (n + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hY : ∀ j, HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B)
      (fderiv ℝ (fun X => torusYj K W H j (A + atLink e' X) B) 0) 0 := fun j =>
    (((contDiff_Yj_A H hc W hb j B).comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero 0).hasFDerivAt
  have hRd : HasFDerivAt (fun X => R (A + atLink e' X)) (fderiv ℝ (fun X => R (A + atLink e' X)) 0) 0 :=
    ((hR.comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero 0).hasFDerivAt
  have hD : HasFDerivAt (fun X => Pfun K W H n s R (A + atLink e' X) B)
      ((∑ j ∈ Finset.Icc 1 n, s ^ j • fderiv ℝ (fun X => torusYj K W H j (A + atLink e' X) B) 0) +
        fderiv ℝ (fun X => R (A + atLink e' X)) 0) 0 := by
    unfold Pfun
    exact (HasFDerivAt.fun_sum fun j _ => (hY j).const_mul (s ^ j)).add hRd
  refine Lib.Misc.norm_le_of_inner_le (by positivity) fun Z => ?_
  rw [inner_coordGrad, hD.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ j ∈ Finset.Icc 1 n, s ^ j * fderiv ℝ (fun X => torusYj K W H j (A + atLink e' X) B) 0 Z ≤
      CY * (1 + ρ) ^ (n + 2) * ‖Z‖ := fun j hj => by
    have hjn : j ≤ n := (Finset.mem_Icc.1 hj).2
    have hb1 := hCY e' A B j hjn _ (hY j) Z
    have hsj : s ^ j ≤ 1 := pow_le_one₀ hs0 hs1
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 j)]
    calc s ^ j * |fderiv ℝ (fun X => torusYj K W H j (A + atLink e' X) B) 0 Z|
        ≤ 1 * (CY * (1 + ‖((A, B) : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N))‖) ^ (n + 2) *
          ‖Z‖) := mul_le_mul hsj hb1 (abs_nonneg _) zero_le_one
      _ ≤ CY * (1 + ρ) ^ (n + 2) * ‖Z‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCY0) (norm_nonneg _)
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
  have h3 := (le_abs_self _).trans (hRb Z)
  nlinarith [norm_nonneg Z]

end YMFlow.M2.Proofs.HSEquation
