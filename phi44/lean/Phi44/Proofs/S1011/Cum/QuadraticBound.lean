module

public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.StepA.Quadratic
import Phi44.Proofs.S8a.StepA.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Derivative bounds for the quadratic energy difference

The quadratic term of the (H3) estimate in Lemma 11.7, paper lines 3694–3698.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

variable {N : ℕ} [NeZero N]

private noncomputable def bilinear (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    TorusField N →L[ℝ] TorusField N →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

private theorem bilinear_apply (A : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusField N) :
    bilinear A x y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [bilinear, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rfl

private theorem quadratic_gradient (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : Aᵀ = A) (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) φ ![x] = (A *ᵥ φ) x := by
  have hd := ((bilinear A).hasFDerivAt_of_bilinear (hasFDerivAt_id φ)
    (hasFDerivAt_id φ)).const_mul (1 / 2 : ℝ)
  simp only [id_eq] at hd
  rw [derivEntry, iteratedFDeriv_one_apply]
  simp_rw [← bilinear_apply]
  rw [hd.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Matrix.cons_val_zero, bilinear_apply]
  have hsym (u v : TorusField N) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    conv_lhs => rw [← hA]
    exact Matrix.dotProduct_transpose_mulVec A u v
  rw [hsym φ, single_dotProduct, one_mul]
  ring

/-- A decaying symmetric kernel provides the two derivative envelopes for
its associated quadratic energy. -/
theorem quadratic_derivBounds (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : Aᵀ = A) {r c K : ℝ} (hrc : r ≤ c) (hK : 0 ≤ K)
    (hdec : ∀ x y, |A x y| ≤ K * Real.exp (-c * torusDist x y)) :
    DerivBound r 1 (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) K ∧
      DerivBound r 2 (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) K := by
  have hzero (x : TorusSite N) : torusDist x x = 0 := by simp [torusDist, cdist]
  have hsmall (x y : TorusSite N) : Real.exp (-c * torusDist x y) ≤ Real.exp (-r * torusDist x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrc) (Real.sqrt_nonneg _))
  have hg (φ : TorusField N) (x : TorusSite N) :
      |(A *ᵥ φ) x| ≤ K * envGrowth r 1 ![x] φ := by
    calc
      _ ≤ ∑ u, |A x u| * |φ u| := by
        simpa only [Matrix.mulVec, dotProduct, abs_mul] using
          Finset.abs_sum_le_sum_abs (fun u => A x u * φ u) Finset.univ
      _ ≤ ∑ u, K * Real.exp (-r * torusDist x u + |φ u|) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Real.exp_add, ← mul_assoc]
        have hφ : |φ u| ≤ Real.exp |φ u| := by
          linarith only [Real.add_one_le_exp |φ u|]
        gcongr
        exact (hdec x u).trans (mul_le_mul_of_nonneg_left (hsmall x u) hK)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_one, Matrix.cons_val_zero,
          hzero, mul_zero, Real.exp_zero] using
          Finset.single_le_sum (f := fun z => Real.exp (-r * torusDist z x) *
            ∑ u, Real.exp (-r * torusDist z u + |φ u|)) (fun _ _ => by positivity) (Finset.mem_univ x)
  refine ⟨?_, ?_⟩
  · intro φ xs
    have hxs : xs = ![xs 0] := by ext j; fin_cases j; rfl
    rw [hxs, quadratic_gradient A hA]
    exact hg φ (xs 0)
  · intro φ xs
    have hxs : xs = ![xs 0, xs 1] := by ext j; fin_cases j <;> rfl
    have hh : derivEntry 2 (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) φ ![xs 0, xs 1] =
        A (xs 0) (xs 1) := congrFun (congrFun (stepA_quad_hessian A hA φ) (xs 0)) (xs 1)
    rw [hxs, hh]
    refine (hdec _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine (stepA_exp_le_env hrc _ _).trans ?_
    unfold env envGrowth
    refine Finset.sum_le_sum fun z _ => le_mul_of_one_le_right (by rw [Pi.one_apply, one_mul]; exact Real.exp_nonneg _) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun u => Real.exp (-r * torusDist z u + |φ u|)) (fun _ _ => by positivity) (Finset.mem_univ z))
    rw [hzero, mul_zero, zero_add]
    exact Real.one_le_exp (abs_nonneg _)

end Phi44.Proofs.Cum
