module

public import SigmaModel.Proofs.Step.FormalBounds.ParameterCurve
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounds on derivatives from a polynomial value bound, L2240

Finite interpolation in a line gives derivative bounds with constants
independent of the dimension of the ambient normed space.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A directional derivative is a fixed linear combination of evaluations
at finitely many equally spaced points on the line. -/
theorem polynomial_directional_derivative {D : ℕ} {f : E → ℝ} {x v : E}
    (hf : DifferentiableAt ℝ f x)
    (h : ParameterCurve D (fun t : ℝ => f (x+t • v))) :
    fderiv ℝ f x v =
      ∑ i ∈ Finset.range (D+1),
        f (x+(i:ℝ) • v) *
          (Lagrange.basis (Finset.range (D+1)) (fun i : ℕ => (i:ℝ)) i).derivative.eval 0 := by
  rw [← hf.lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => f (x+t • v)) 0 = _
  have he := funext (curve_interpolation h)
  rw [he]
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [deriv_const_mul]
    · rw [Polynomial.deriv]
    · exact (Polynomial.differentiable _).differentiableAt
  · intro i _
    fun_prop

noncomputable def derivativeConstant (D : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (D+1),
    |(Lagrange.basis (Finset.range (D+1)) (fun i : ℕ => (i:ℝ)) i).derivative.eval 0|

private theorem derivativeConstant_nonneg (D : ℕ) : 0 ≤ derivativeConstant D :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem polynomial_directional_curve {D : ℕ} {f : E → ℝ}
    (hf : Differentiable ℝ f)
    (h : ∀ x v, ParameterCurve D (fun t : ℝ => f (x+t • v))) (w x v : E) :
    ParameterCurve D (fun t : ℝ => fderiv ℝ f (x+t • v) w) := by
  have he (t : ℝ) := polynomial_directional_derivative (hf (x+t • v)) (h (x+t • v) w)
  rw [funext he]
  apply curve_sum
  intro i _
  have hcurve : ParameterCurve D (fun t : ℝ => f (x+t • v+(i:ℝ) • w)) := by
    simpa only [add_right_comm] using h (x+(i:ℝ) • w) v
  simpa only [Nat.add_zero] using curve_mul hcurve (curve_const _ 0)

private theorem iterated_derivative_curve {D m : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x v, ParameterCurve D (fun t : ℝ => f (x+t • v)))
    (w : Fin m → E) (x v : E) :
    ParameterCurve D (fun t : ℝ => iteratedFDeriv ℝ m f (x+t • v) w) := by
  induction m generalizing x v with
  | zero => simpa only [iteratedFDeriv_zero_apply] using h x v
  | succ m ih =>
    let F := fun y => iteratedFDeriv ℝ m f y (Fin.tail w)
    have hd := hf.differentiable_iteratedFDeriv (m := m) (by
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have hF : Differentiable ℝ F := hd.continuousMultilinear_apply_const (Fin.tail w)
    have he (t : ℝ) : iteratedFDeriv ℝ (m+1) f (x+t • v) w =
        fderiv ℝ F (x+t • v) (w 0) :=
      (hd (x+t • v)).iteratedFDeriv_succ_apply_left'
    rw [funext he]
    exact polynomial_directional_curve hF (fun x v => ih (Fin.tail w) x v) (w 0) x v

/-- Uniform bounds on polynomial directional derivatives from values on a
ball. The radius budget includes the displacements of the interpolation nodes. -/
theorem polynomial_derivative_bound {D m : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x v, ParameterCurve D (fun t : ℝ => f (x+t • v)))
    {δ B R : ℝ} (hδ : 0 < δ)
    (hval : ∀ x, ‖x‖ ≤ R → |f x| ≤ B) (x : E) (w : Fin m → E)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hx : ‖x‖+(m:ℝ)*δ*D ≤ R) :
    |iteratedFDeriv ℝ m f x w| ≤ (derivativeConstant D / δ)^m * B := by
  induction m generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply,pow_zero,one_mul]
    exact hval x (by simpa using hx)
  | succ m ih =>
    let F := fun y => iteratedFDeriv ℝ m f y (Fin.tail w)
    have hd := hf.differentiable_iteratedFDeriv (m := m) (by
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have hF : Differentiable ℝ F := hd.continuousMultilinear_apply_const (Fin.tail w)
    rw [(hd x).iteratedFDeriv_succ_apply_left']
    have he := polynomial_directional_derivative (hF x)
      (iterated_derivative_curve hf h (Fin.tail w) x (δ • w 0))
    rw [map_smul,smul_eq_mul] at he
    have hb (i : ℕ) (hi : i ∈ Finset.range (D+1)) :
      |F (x+(i:ℝ) • (δ • w 0))| ≤ (derivativeConstant D / δ)^m * B := by
      apply ih _ _ (fun i => hw i.succ)
      have hd : (i : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnorm := norm_add_le x ((i:ℝ) • (δ • w 0))
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,
        abs_of_pos hδ] at hnorm
      have hmul := mul_le_mul_of_nonneg_left (hw 0) (by positivity : 0 ≤ (i:ℝ)*δ)
      push_cast at hx
      nlinarith only [hnorm,hmul,mul_le_mul_of_nonneg_right hd hδ.le,hx]
    have hsum := Finset.abs_sum_le_sum_abs
      (fun i : ℕ => F (x+(i:ℝ) • (δ • w 0)) *
        (Lagrange.basis (Finset.range (D+1)) (fun i : ℕ => (i:ℝ)) i).derivative.eval 0)
      (Finset.range (D+1))
    rw [← he,abs_mul,abs_of_pos hδ] at hsum
    have hle : δ*|fderiv ℝ F x (w 0)| ≤
        ((derivativeConstant D / δ)^m*B)*derivativeConstant D := by
      refine hsum.trans ?_
      unfold derivativeConstant at ⊢
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb i hi) (abs_nonneg _)
    rw [pow_succ]
    have hh := (le_div_iff₀ hδ).mpr (by simpa only [mul_comm δ] using hle)
    refine hh.trans_eq ?_
    ring

end SigmaModel.DriftTorusMatch



