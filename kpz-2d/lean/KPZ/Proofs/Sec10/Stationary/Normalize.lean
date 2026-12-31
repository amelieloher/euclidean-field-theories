module

public import KPZ.Defs.Growth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! Removing an additive constant from the logarithm of the heat average in
Step 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory

namespace KPZ.StationaryProof

public theorem normalize_heat_log {t : ℝ} (ht : 0 < t) (y : Plane) (c : ℝ)
    (g : Plane → ℝ) (hg : Integrable fun x => heatKernel t (y - x) * Real.exp (g x)) :
    Real.log (∫ x, heatKernel t (y - x) * Real.exp (g x - c)) =
      Real.log (∫ x, heatKernel t (y - x) * Real.exp (g x)) - c := by
  let f (x : Plane) := heatKernel t (y - x) * Real.exp (g x)
  have hp (x : Plane) : 0 < f x :=
    mul_pos (Foundations.HeightHeat.kernel_pos ht _) (Real.exp_pos _)
  have hpos : 0 < ∫ x, f x := by
    refine (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hg).2 ?_
    have he : Function.support f = Set.univ := Set.eq_univ_of_forall (fun x => (hp x).ne')
    rw [he]
    simp
  simp_rw [Real.exp_sub, ← mul_div_assoc]
  rw [integral_div, Real.log_div hpos.ne' (Real.exp_ne_zero _), Real.log_exp]

end KPZ.StationaryProof
