module

public import Phi44.Proofs.P1.Couple.CoordinateIBP

/-!
# The wave score relative to its covariance

The quadratic comparison in Step 2 of Theorem C, paper lines 3285
and 3314–3318.
-/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def matrixCLM (P : Matrix X X ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, P i j • ContinuousLinearMap.proj j

omit [DecidableEq X] in
private theorem matrixCLM_apply (P : Matrix X X ℝ) (z : X → ℝ) :
    matrixCLM P z = P *ᵥ z := by
  ext i
  simp only [matrixCLM, ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]

omit [DecidableEq X] in
private theorem quadratic_hasFDerivAt (P : Matrix X X ℝ) (z : X → ℝ) :
    HasFDerivAt (fun x => (1 / 2) * (x ⬝ᵥ (P *ᵥ x)))
      ((1 / 2 : ℝ) • (∑ j, (z j • ((ContinuousLinearMap.proj j).comp (matrixCLM P)) +
        (P *ᵥ z) j • (ContinuousLinearMap.proj j)))) z := by
  have h (j : X) :
      HasFDerivAt (fun x => x j * (P *ᵥ x) j)
        (z j • ((ContinuousLinearMap.proj j).comp (matrixCLM P)) +
          (P *ᵥ z) j • (ContinuousLinearMap.proj j)) z := by
    have hrow : (fun x => (P *ᵥ x) j) = ⇑((ContinuousLinearMap.proj j).comp (matrixCLM P)) := by
      funext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixCLM_apply]
    have hrow' : HasFDerivAt (fun x => (P *ᵥ x) j)
        ((ContinuousLinearMap.proj j).comp (matrixCLM P)) z := by
      rw [hrow]
      exact ContinuousLinearMap.hasFDerivAt _
    have hcol : HasFDerivAt (fun x : X → ℝ => x j)
        (ContinuousLinearMap.proj j : (X → ℝ) →L[ℝ] ℝ) z := by
      change HasFDerivAt (⇑(ContinuousLinearMap.proj j : (X → ℝ) →L[ℝ] ℝ)) _ z
      exact ContinuousLinearMap.hasFDerivAt _
    exact hcol.mul hrow'
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)
  exact hsum.const_mul (1 / 2)

private theorem quadratic_partial (P : Matrix X X ℝ) (hP : Pᵀ = P) (i : X) (z : X → ℝ) :
    sitePartial i (fun x => (1 / 2) * (x ⬝ᵥ (P *ᵥ x))) z = (P *ᵥ z) i := by
  rw [sitePartial, (quadratic_hasFDerivAt P z).fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, matrixCLM_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs (j : X) : P j i = P i j := congrFun (congrFun hP i) j
  simp_rw [hs, mul_comm (z _), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- On a covariance eigenmode, the force relative to the covariance equals
the negative of the projected generator. -/
public theorem coupling_wave_relative_score {N : ℕ} [NeZero N] (j : TorusSite N)
    (P : Matrix (TorusSite N) (TorusSite N) ℝ) (hP : Pᵀ = P)
    {H : TorusField N → ℝ} (hH : Differentiable ℝ H) (hD : HasGibbsDensity H)
    (hfield : ∀ i : TorusSite N, MemLp (fun z => z i) 2 (gibbsLaw H))
    (hscore : ∀ i : TorusSite N, MemLp (sitePartial i H) 2 (gibbsLaw H))
    (heig : ∀ x : TorusSite N,
      ∑ i, (P x i : ℂ) * waveCoeff j i =
        (((sqNorm (gibbsLaw H) (wave j)).toReal : ℂ)⁻¹) * waveCoeff j x) :
    let V := fun x => H x - (1 / 2) * (x ⬝ᵥ (P *ᵥ x))
    ∀ z, ∑ i, waveCoeff j i * (sitePartial i V z : ℂ) =
      -(perpPart (gibbsLaw H) (wave j) (generator H (wave j)) z) := by
  intro V z
  have hV (i : TorusSite N) : sitePartial i V z = sitePartial i H z - (P *ᵥ z) i := by
    change (fderiv ℝ (fun x => H x - (1 / 2) * (x ⬝ᵥ (P *ᵥ x))) z) (Pi.single i 1) = _
    rw [fderiv_fun_sub (hH z) (quadratic_hasFDerivAt P z).differentiableAt, sub_apply]
    exact congrArg (sitePartial i H z - ·) (quadratic_partial P hP i z)
  have hc : (∑ i, waveCoeff j i * ((P *ᵥ z) i : ℂ)) =
      (((sqNorm (gibbsLaw H) (wave j)).toReal : ℂ)⁻¹) * wave j z := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      wave]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs (i : TorusSite N) : P i x = P x i := congrFun (congrFun hP x) i
    simp_rw [hs, show ∀ i, waveCoeff j i * ((P x i : ℂ) * (z x : ℂ)) =
      ((P x i : ℂ) * waveCoeff j i) * (z x : ℂ) by intro i; ring,
      ← Finset.sum_mul, heig, mul_assoc]
  simp only [hV, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, hc,
    coupling_wave_perp_generator j hH hD hfield hscore]
  unfold generator
  have hpartial (i : TorusSite N) : partialAt (wave j) i = fun _ => waveCoeff j i := by
    let L : TorusField N →L[ℝ] ℂ :=
      ∑ x, waveCoeff j x • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj x))
    have hL : (L : TorusField N → ℂ) = wave j := by
      funext x
      simp only [L, wave, sum_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    funext x
    rw [partialAt, ← hL, L.hasFDerivAt.fderiv]
    simp only [L, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.single_apply, apply_ite,
      Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [hpartial]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub, ← Finset.sum_neg_distrib, neg_add_rev]
  simp only [neg_neg]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Phi44.Proofs
