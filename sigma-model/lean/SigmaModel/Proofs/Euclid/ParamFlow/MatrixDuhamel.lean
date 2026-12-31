module

public import SigmaModel.Proofs.Euclid.ParamFlow.LinearDuhamel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Matrix form of variation of constants, in the coordinates of P2:L2627–2633. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Set MeasureTheory
open scoped NNReal Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Coordinate matrix as a bounded operator, using the ordinary coordinate sup norm. -/
def matrixLinear : Matrix I I ℝ ≃L[ℝ] ((I → ℝ) →L[ℝ] (I → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

@[simp] theorem matrixLinear_apply (A : Matrix I I ℝ) (v : I → ℝ) (c : I) :
    matrixLinear A v c = ∑ e, A c e * v e := rfl

@[simp] theorem matrixLinear_one : matrixLinear (1 : Matrix I I ℝ) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact Matrix.one_mulVec v

theorem matrixLinear_mul (A B : Matrix I I ℝ) :
    matrixLinear (A * B) = matrixLinear A * matrixLinear B := by
  apply ContinuousLinearMap.ext
  intro v
  exact (Matrix.mulVec_mulVec v A B).symm

theorem matrixLinear_norm_le (A : Matrix I I ℝ) {K : ℝ≥0}
    (hK : ∀ c e, |A c e| ≤ K) :
    ‖matrixLinear A‖₊ ≤ Fintype.card I * K := by
  change ‖matrixLinear A‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg v))).mpr
  intro c
  rw [matrixLinear_apply]
  calc
    _ ≤ ∑ e, ‖A c e * v e‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, (K : ℝ) * ‖v‖ := by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hK c e) (norm_le_pi_norm _ _) (norm_nonneg _) K.coe_nonneg
    _ = _ := by simp; ring

/-- Duhamel formula and interval integrability for a matrix propagator. -/
theorem matrix_duhamel {A : ℝ → Matrix I I ℝ} {G : ℝ → ℝ → Matrix I I ℝ}
    {K : ℝ≥0} (hA : ∀ c e, Continuous (fun s => A s c e))
    (hAb : ∀ t c e, |A t c e| ≤ K) (hG0 : ∀ s, G s s = 1)
    (hG : ∀ s t c e, HasDerivAt (fun r => G r s c e)
      (∑ k, A t c k * G t s k e) t)
    {f v : ℝ → I → ℝ} (hf : Continuous f) (hv : Continuous v)
    (t : ℝ) (ht : 0 ≤ t)
    (he : ∀ r ∈ Icc 0 t, v r = ∫ s in 0..r, (fun c => ∑ e, A s c e * v s e) + f s)
    (c : I) :
    IntervalIntegrable (fun s => ∑ e, G t s c e * f s e) volume 0 t ∧
      v t c = ∫ s in 0..t, ∑ e, G t s c e * f s e := by
  let A' := fun t => matrixLinear (A t)
  let G' := fun t s => matrixLinear (G t s)
  have hAc : Continuous A' :=
    matrixLinear.continuous.comp (continuous_pi fun c => continuous_pi (hA c))
  have hAb' : ∀ t, ‖A' t‖₊ ≤ Fintype.card I * K := fun t =>
    matrixLinear_norm_le (A t) (hAb t)
  have hG0' (s : ℝ) : G' s s = 1 := by simp [G',hG0]
  have hG' (s t : ℝ) : HasDerivAt (fun r => G' r s) (A' t * G' t s) t := by
    let L : (I → I → ℝ) →L[ℝ] ((I → ℝ) →L[ℝ] (I → ℝ)) :=
      matrixLinear.toContinuousLinearMap
    have hd' : HasDerivAt (fun r (i j : I) => G r s i j)
        (fun (i j : I) => (A t * G t s) i j) t :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hG s t i)
    have h := HasFDerivAt.comp_hasDerivAt (F := I → I → ℝ) t
      (L.hasFDerivAt (x := G t s)) hd'
    change HasDerivAt (fun r => matrixLinear (G r s)) (matrixLinear (A t * G t s)) t at h
    simpa only [A',G',matrixLinear_mul] using h
  have h := linear_duhamel hAc hAb' hG0' hG' hf hv t ht he
  let ev : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  refine ⟨⟨ev.integrable_comp h.1.1,ev.integrable_comp h.1.2⟩,?_⟩
  have hh := congrArg ev h.2
  rw [← ev.intervalIntegral_comp_comm h.1] at hh
  exact hh

end

end SigmaModel.EuclidParamFlowTools
