module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S1314.TwoGrad.RareEvent
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Vector clipping in the rare-event estimate

The componentwise tail estimates sum by Cauchy–Schwarz. Smooth
approximants may be taken arbitrarily close in both the field norm
and the norm of the matrix of field derivatives.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Componentwise rare-event clipping, summed over the sites. -/
public theorem field_clip_pairing_le {I J : Type*} [Fintype I] [Fintype J]
    {μ : Measure (I → ℝ)} {v v' w : (I → ℝ) → J → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hv' : ∀ i, MemLp (fun φ => v' φ i) 2 μ)
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ)
    (E : J → Set (I → ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hs : ∀ i, ∀ᵐ φ ∂μ, φ ∉ E i → v φ i = v' φ i)
    (hb : ∀ i, ∀ᵐ φ ∂μ, ‖v φ i - v' φ i‖ ≤ ‖v φ i‖) :
    ‖l2InnerField μ (fun φ i => v φ i - v' φ i) w‖ ≤
      Real.sqrt (sqNormField μ v).toReal *
        Real.sqrt (∑ i, ∫ φ in E i, ‖w φ i‖ ^ 2 ∂μ) := by
  let V (i : J) := Real.sqrt (∫ φ, ‖v φ i‖ ^ 2 ∂μ)
  let W (i : J) := Real.sqrt (∫ φ in E i, ‖w φ i‖ ^ 2 ∂μ)
  have he (i) := clip_pairing_le (hv i) (hv' i) (hw i) (E i) (hE i) (hs i) (hb i)
  unfold l2InnerField
  have hInt (i) : Integrable (fun φ => conj (v φ i - v' φ i) * w φ i) μ :=
    OneForm.integrableInner ((hv i).sub (hv' i)) (hw i)
  change ‖∫ φ, ∑ i, conj (v φ i - v' φ i) * w φ i ∂μ‖ ≤ _
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  have hh : (∑ i, V i * W i) ^ 2 ≤ (∑ i, V i ^ 2) * ∑ i, W i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) V W
  have hV : (∑ i, V i ^ 2) = (sqNormField μ v).toReal := by
    rw [← integral_normsq_field hv, integral_finsetSum _ (fun i _ => OneForm.integrableNormSq (hv i))]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hW : (∑ i, W i ^ 2) = ∑ i, ∫ φ in E i, ‖w φ i‖ ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (by positivity)]
  simpa only [hV, hW] using hh

/-- Sum the componentwise approximation errors in the squared field norm. -/
public theorem smooth_vector_error_sum {I J : Type*} [Fintype I] [Fintype J]
    {μ : Measure (I → ℝ)} (f : (I → ℝ) → J → ℂ)
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) {ε : ℝ}
    (h : ∀ i, Real.sqrt (sqNorm μ (fun φ => f φ i)).toReal ≤ ε) :
    (sqNormField μ f).toReal ≤ (Fintype.card J : ℝ) * ε ^ 2 := by
  rw [← integral_normsq_field hf, integral_finsetSum _ (fun x _ => OneForm.integrableNormSq (hf x))]
  calc
    _ ≤ ∑ _ : J, ε ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← OneForm.sqNormReal (hf i)]
      exact (Real.sq_sqrt ENNReal.toReal_nonneg).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)
    _ = _ := by simp

end Phi44.Proofs.TwoGrad
