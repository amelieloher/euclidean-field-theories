module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.CutoffError
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Summing the cutoff pairings

The Cauchy–Schwarz step in line 5290 sums the two one-block
errors using the total cutoff energy and the total squared
error of the localized correctors.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem sum_mul_sqrt_le {I : Type*} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, Real.sqrt (a i) * Real.sqrt (b i)) ≤
      Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, b i) := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => ha i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hb i)]
  simpa only [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] using he

/-- Summing the local cutoff bound yields the pairing error in
terms of the total cutoff energy and the local squared errors. -/
public theorem summed_cutoff_pairing_le (hOne : OneFormIdentity.Stmt)
    {L : ℕ} [NeZero L] {I : Type*} [Fintype I] (mass g r : ℝ)
    (hg : 0 < g) (hr : 0 < r)
    (u : TorusField L → TorusSite L → ℂ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 (torusGibbs L mass g))
    (v nv p z w : I → TorusField L → TorusSite L → ℂ)
    (GP Gz Gw : I → TorusSite L → TorusField L → TorusSite L → ℂ)
    (χ : I → TorusSite L → ℝ)
    (hwEq : ∀ i φ x, w i φ x = (χ i x : ℂ) * u φ x)
    (hs : ∀ i x, χ i x ≠ 1 → ∀ φ, v i φ x = 0 ∧ nv i φ x = 0)
    (hp : ∀ i, IsHResolvent (torusGibbs L mass g) mass g r (v i) (p i) (GP i))
    (hz : ∀ i, IsHResolvent (torusGibbs L mass g) mass g r (w i) (z i) (Gz i))
    (hw : ∀ i, HVecDomain (torusGibbs L mass g) (w i) (Gw i))
    (hnv : ∀ i x, MemLp (fun φ => nv i φ x) 2 (torusGibbs L mass g)) :
    let μ := torusGibbs L mass g
    ‖l2InnerField μ (fun φ x => ∑ i, (v i φ x - nv i φ x)) u‖ ≤
      r * Real.sqrt (∑ i, (sqNormField μ (v i)).toReal) *
        Real.sqrt (∑ i, (hForm μ mass g (w i) (Gw i) (w i) (Gw i)).re) +
      Real.sqrt (∑ i, (sqNormField μ (p i - nv i)).toReal) *
        Real.sqrt (∑ i, (sqNormField μ (w i)).toReal) := by
  intro μ
  let V (i : I) := (sqNormField μ (v i)).toReal
  let W (i : I) := (hForm μ mass g (w i) (Gw i) (w i) (Gw i)).re
  let E (i : I) := (sqNormField μ (p i - nv i)).toReal
  let U (i : I) := (sqNormField μ (w i)).toReal
  let H (i : I) := l2InnerField μ (fun φ x => v i φ x - nv i φ x) u
  have he : l2InnerField μ (fun φ x => ∑ i, (v i φ x - nv i φ x)) u = ∑ i, H i := by
    have hInt (i : I) : Integrable (fun φ => ∑ x, conj (v i φ x - nv i φ x) * u φ x) μ :=
      integrable_finsetSum _ fun x _ => OneForm.integrableInner (((hp i).2.1 x).sub (hnv i x)) (hu x)
    change (∫ φ, ∑ x, conj (∑ i, (v i φ x - nv i φ x)) * u φ x ∂μ) = _
    simp only [map_sum, Finset.sum_mul]
    rw [show (fun φ => ∑ x, ∑ i, conj (v i φ x - nv i φ x) * u φ x) =
        (fun φ => ∑ i, ∑ x, conj (v i φ x - nv i φ x) * u φ x)
          from funext fun _ => Finset.sum_comm, integral_finsetSum _ fun i _ => hInt i]
    rfl
  have hh (i : I) : ‖H i‖ ≤
      r * (Real.sqrt (V i) * Real.sqrt (W i)) + Real.sqrt (E i) * Real.sqrt (U i) := by
    rw [mul_left_comm r]
    exact local_cutoff_pairing_le hOne mass g r hg (v i) (nv i) (p i) (z i) u (w i)
      (GP i) (Gz i) (Gw i) (χ i) (hwEq i) (hs i) (hp i) (hz i) (hw i) (hnv i)
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hh i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_mul_sqrt_le V W
    (fun _ => ENNReal.toReal_nonneg) (fun i => corrector_form_nonneg hOne mass g hg _ _ (hw i))) hr.le)
    (sum_mul_sqrt_le E U (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg))

end Phi44.Proofs.TwoGrad
