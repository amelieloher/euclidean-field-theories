module

public import SigmaModel.Statements.Entropy.Windows
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# EntropyMeanWindowBound (P2:L5763–5766).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

theorem EntropyMeanWindowBound.proof : EntropyMeanWindowBound.Stmt := by
  intro W I _ _ μ _ d h C K hh hcard hC hK hm h1 hsq
  have hCK : C * K ≠ ∞ := ENNReal.mul_ne_top hC.ne hK.ne
  -- Cauchy-Schwarz on μ × counting
  have key : (∑ i, ∫⁻ w, d i w ∂μ) ≤
      (∑ i, ∫⁻ w, d i w ^ 2 ∂μ) ^ (1/2:ℝ) * ((Fintype.card I : ℝ≥0∞)) ^ (1/2:ℝ) := by
    have e1 : ∀ i, ∫⁻ w, d i w ∂μ ≤ (∫⁻ w, d i w ^ 2 ∂μ) ^ (1/2:ℝ) := by
      intro i
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hm i).aemeasurable (g := fun _ => 1) aemeasurable_const
      simpa using this
    have e2 := ENNReal.inner_le_Lp_mul_Lq Finset.univ
      (fun i => (∫⁻ w, d i w ^ 2 ∂μ) ^ (1/2:ℝ)) (fun _ : I => (1:ℝ≥0∞))
      Real.HolderConjugate.two_two
    refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
    have e3 : ∀ x : ℝ≥0∞, (x ^ (2⁻¹:ℝ)) ^ (2:ℕ) = x := by
      intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simpa [e3] using e2
  have hs : (∑ i, ∫⁻ w, d i w ^ 2 ∂μ) ≤ C * K / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]; exact hsq
  have hc : ((Fintype.card I : ℝ≥0∞)) ^ (1/2:ℝ) ≤ h := by
    calc _ ≤ ((h : ℝ≥0∞) ^ 2) ^ (1/2:ℝ) := ENNReal.rpow_le_rpow hcard (by norm_num)
      _ = h := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h0 : (h : ℝ≥0∞) ≠ 0 := by simp; omega
  have ht : (h : ℝ≥0∞) ≠ ∞ := by simp
  calc _ ≤ ((C * K / 2) ^ (1/2:ℝ) * h) / (h:ℝ≥0∞)^2 := by
        gcongr
        exact key.trans (mul_le_mul' (ENNReal.rpow_le_rpow hs (by norm_num)) hc)
    _ = _ := by
        rw [pow_two, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), div_eq_mul_inv,
          mul_assoc, ← mul_assoc (h:ℝ≥0∞), ENNReal.mul_inv_cancel h0 ht, one_mul]; rfl

end SigmaModel
