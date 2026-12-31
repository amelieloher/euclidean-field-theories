module

public import SigmaModel.Statements.Lift.Copy
import SigmaModel.Proofs.Lift.CopyMatrices.Proof
import SigmaModel.Proofs.Lift.Products.Measurability
import SigmaModel.Proofs.Tools.Kernels.Schur

/-!
# LiftCopyNorms

Apply mixed-norm Schur to the deterministic entry majorant of the copy error,
L4143–L4148 and L4162–L4164.
-/

public section

namespace SigmaModel

open MeasureTheory
open scoped Matrix

theorem LiftCopyNorms.proof : LiftCopyNorms.Stmt := by
  intro n ρ H₀ hρ hρ' hH
  obtain ⟨C, hC, hmat⟩ := LiftCopyMatrices.proof n ρ H₀ hρ hρ' hH
  refine ⟨C, hC, ?_⟩
  intro φ L hφ hL g X i m h hh hX U hU Ω E _ _ _ μ p q hp hUmeas f hf
  obtain ⟨J, D, hnn, hdom, hJ, hD⟩ := hmat φ L hφ hL X i m h hh hX U hU q
  let V := fun ω j => U j (q j ω) (q (j + 1) ω)
  let K := fun ω => liftDegreeKernel h (X.liftProduct (V ω) i (m + 1)) -
    liftDegreeKernel h (X.liftTailCopy g (V ω) i m)
  let r := C * ρ ^ m
  let t := (L : ℝ) ^ (h * (m + 1))
  have hr : 0 ≤ r := by positivity
  have ht : 0 ≤ t := by positivity
  have hpow : (L : ℝ) ^ (2 * h * (m + 1)) = t ^ 2 := by
    dsimp [t]
    rw [← pow_mul]
    congr 1
    ring
  have hmeas : ∀ x y, Measurable fun ω => K ω x y := by
    intro x y
    exact (liftDegreeKernel_measurable h _ (X.liftProduct_measurable V hUmeas i (m+1))
      x y).sub (liftDegreeKernel_measurable h _
        (X.liftTailCopy_measurable g V hUmeas i m) x y)
  have hdiff (x) : AEStronglyMeasurable (fun ω => liftKernelAct (K ω) f x ω) μ :=
    liftKernelAct_aestronglyMeasurable K f hmeas (fun y => (hf y).aestronglyMeasurable) x
  have hrow (x) : ∑ y, D x y ≤ r := by
    simpa [r, tsum_fintype, Real.norm_eq_abs, abs_of_nonneg (hnn x _).2] using (hD.1 x).2
  have hcol (y) : ∑ x, D x y ≤ r * t ^ 2 := by
    simpa [r, hpow, tsum_fintype, Real.norm_eq_abs, abs_of_nonneg (hnn _ y).2] using
      (hD.2 y).2
  have hpoint (x) (ω : Ω) :
      ‖liftKernelAct (K ω) f x ω‖ ≤ ∑ y, D x y * ‖f y ω‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hdom ω x y).2 (norm_nonneg _)
  obtain ⟨hm, hb⟩ := Tools.schur_of_real_sums μ hp hr (by positivity : 0 ≤ r*t^2)
    D (fun x y => (hnn x y).2) hrow hcol f
    (fun x ω => liftKernelAct (K ω) f x ω) hf hdiff
    (fun x => Filter.Eventually.of_forall (hpoint x))
  rw [show r * (r*t^2) = (r*t)^2 by ring, Real.sqrt_sq (mul_nonneg hr ht)] at hb
  exact ⟨hm, hb⟩

end SigmaModel
