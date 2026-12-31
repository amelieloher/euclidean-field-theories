module

public import Phi44.Proofs.S12.Transfers.ChainMean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiating the conditional Gaussian center

The derivative is the matrix (I-\Sigma H_m'') from paper line 4056.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Transfers

private theorem score_partial {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField N) (i j : TorusSite N) :
    partialAt (fun y => partialAt H i y) j z = hessian H z i j := by
  symm
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdf := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- The classical derivative of a component of the Gaussian center. -/
public theorem center_partial {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (S : Matrix (TorusSite N) (TorusSite N) ℝ)
    (z : TorusField N) (i j : TorusSite N) :
    partialAt (fun x => ((x i - (S *ᵥ fun k => partialAt H k x) i : ℝ) : ℂ)) j z =
      ((1 - S * hessian H z : Matrix (TorusSite N) (TorusSite N) ℝ) i j : ℂ) := by
  have hd (k : TorusSite N) : Differentiable ℝ (fun x => partialAt H k x) :=
    ((hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).clm_apply (differentiable_const _)
  let V (x : TorusField N) : ℝ := ∑ k, S i k * partialAt H k x
  have hV : Differentiable ℝ V := Differentiable.fun_sum fun k _ => (hd k).const_mul _
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) i).hasFDerivAt (x := z)
  have he (k : TorusSite N) : fderiv ℝ (fun x => S i k * partialAt H k x) z (Pi.single j 1) =
      S i k * hessian H z k j := by
    rw [fderiv_const_mul (hd k z)]
    simp only [_root_.smul_apply, smul_eq_mul, ← score_partial hH z k j, partialAt]
  have hV' : fderiv ℝ V z (Pi.single j 1) = (S * hessian H z) i j := by
    simp only [V, fderiv_fun_sum (fun k _ => (hd k z).const_mul (S i k)), _root_.sum_apply, he, Matrix.mul_apply]
  have hD := (hproj.sub (hV z).hasFDerivAt)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z hD
  change fderiv ℝ (fun x => Complex.ofReal ((ContinuousLinearMap.proj i : TorusField N →L[ℝ] ℝ) x - V x))
    z (Pi.single j 1) = _
  have hcr : fderiv ℝ (fun x => Complex.ofReal
      ((ContinuousLinearMap.proj i : TorusField N →L[ℝ] ℝ) x - V x)) z =
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i : TorusField N →L[ℝ] ℝ) - fderiv ℝ V z) := hc.fderiv
  rw [hcr]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, hV', ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, Matrix.sub_apply]
  have hI : (Pi.single j (1 : ℝ) : TorusField N) i = (1 : Matrix (TorusSite N) (TorusSite N) ℝ) i j := by
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [hI]

end Phi44.Proofs.Transfers
