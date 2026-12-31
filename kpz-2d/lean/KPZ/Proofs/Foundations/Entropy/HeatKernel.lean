module

public import KPZ.Statements.Foundations.Analysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Donsker–Varadhan for the heat kernel

Proves `KPZ.Foundations.donskerVaradhan` (`KPZ.Foundations.DonskerVaradhan.Stmt`,
Section 2): the variational form of `F_s(H, x) = log ∫ p_s(x - y) e^{H(y)} dy`.

Proof: with `q = p e^H / Z`, `m log (m / q) ≥ m - q`
pointwise, and `∫ q = 1`; equality for `m = q`. No relative-entropy machinery is needed.
-/

public section

open MeasureTheory

namespace KPZ.Foundations.Entropy

/-- `m log (m / q) ≥ m - q` for `m ≥ 0`, `q > 0`. -/
private lemma sub_le_mul_log {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    m - q ≤ m * Real.log (m / q) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [hq.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hm)
    have h2 : Real.log (m / q) = -Real.log (q / m) := by rw [← Real.log_inv, inv_div]
    have h3 : m * (q / m - 1) = q - m := by field_simp
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h hm.le]

end KPZ.Foundations.Entropy

namespace KPZ.Foundations

open Entropy in
/-- **Donsker–Varadhan**, the variational form of (2.3) (Section 2). -/
theorem donskerVaradhan : DonskerVaradhan.Stmt := by
  intro s hs H x hH hint
  have hp : ∀ y, 0 < heatKernel s (x - y) := fun y => KPZ.Foundations.HeightHeat.kernel_pos hs _
  have hpm := KPZ.measurable_heatKernel_sub_left s x
  set Z : ℝ := ∫ y, heatKernel s (x - y) * Real.exp (H y) with hZ
  have hZpos : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg (fun y => ?_) hint).2 ?_
    · exact (mul_pos (hp y) (Real.exp_pos _)).le
    · have : Function.support (fun y => heatKernel s (x - y) * Real.exp (H y)) = Set.univ :=
        Set.eq_univ_of_forall fun y => (mul_pos (hp y) (Real.exp_pos _)).ne'
      rw [this]; simp
  have hF : smoothedHeight s H x = Real.log Z := rfl
  refine ⟨fun m hm hm0 hm1 hHm hmlog => ?_, fun hHint => ?_⟩
  · have hmint : Integrable m := by
      by_contra h
      rw [integral_undef h] at hm1; exact zero_ne_one hm1
    set q : Plane → ℝ := fun y => heatKernel s (x - y) * Real.exp (H y) / Z with hq
    have hqint : Integrable q := hint.div_const Z
    have hq1 : ∫ y, q y = 1 := by
      simp only [hq]; rw [integral_div]; exact div_self hZpos.ne'
    have hqpos : ∀ y, 0 < q y := fun y => div_pos (mul_pos (hp y) (Real.exp_pos _)) hZpos
    have hid : ∀ y, m y * Real.log (m y / q y) =
        m y * Real.log (m y / heatKernel s (x - y)) - H y * m y + Real.log Z * m y := by
      intro y
      rcases (hm0 y).eq_or_lt with h0 | h0
      · simp [← h0]
      · have h1 : Real.log (m y / q y) = Real.log (m y) - Real.log (q y) :=
          Real.log_div h0.ne' (hqpos y).ne'
        have h2 : Real.log (m y / heatKernel s (x - y)) =
            Real.log (m y) - Real.log (heatKernel s (x - y)) :=
          Real.log_div h0.ne' (hp y).ne'
        have h3 : Real.log (q y) = Real.log (heatKernel s (x - y)) + H y - Real.log Z := by
          simp only [hq]
          rw [Real.log_div (mul_pos (hp y) (Real.exp_pos _)).ne' hZpos.ne',
            Real.log_mul (hp y).ne' (Real.exp_pos _).ne', Real.log_exp]
        rw [h1, h2, h3]; ring
    have hrhs : Integrable fun y => m y * Real.log (m y / q y) := by
      have := (hmlog.sub hHm).add (hmint.const_mul (Real.log Z))
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; rw [hid]
    have hle : ∫ y, (m y - q y) ≤ ∫ y, m y * Real.log (m y / q y) :=
      integral_mono (hmint.sub hqint) hrhs fun y => sub_le_mul_log (hm0 y) (hqpos y)
    rw [integral_sub hmint hqint, hm1, hq1] at hle
    have : ∫ y, m y * Real.log (m y / q y) =
        (∫ y, m y * Real.log (m y / heatKernel s (x - y))) - (∫ y, H y * m y) +
          Real.log Z * 1 := by
      simp_rw [hid]
      have h1 : Integrable fun y => m y * Real.log (m y / heatKernel s (x - y)) - H y * m y :=
        hmlog.sub hHm
      rw [integral_add h1 (hmint.const_mul _), integral_sub hmlog hHm, integral_const_mul, hm1]
    rw [this] at hle
    rw [hF]; linarith
  · intro m
    have hmeq : ∀ y, m y = heatKernel s (x - y) * Real.exp (H y) / Z := fun y => by
      simp only [m, hF]
      rw [Real.exp_sub, Real.exp_log hZpos]; ring
    have hm0 : ∀ y, 0 ≤ m y := fun y => by
      rw [hmeq]; exact (div_pos (mul_pos (hp y) (Real.exp_pos _)) hZpos).le
    have hmint : Integrable m := by
      have := hint.div_const Z
      exact this.congr (ae_of_all _ fun y => (hmeq y).symm)
    have hm1 : ∫ y, m y = 1 := by
      simp_rw [hmeq]; rw [integral_div]; exact div_self hZpos.ne'
    have hHm : Integrable fun y => H y * m y := by
      have := hHint.div_const Z
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only [hmeq]; ring
    have hlogeq : ∀ y, m y * Real.log (m y / heatKernel s (x - y)) =
        H y * m y - Real.log Z * m y := fun y => by
      have : m y / heatKernel s (x - y) = Real.exp (H y - Real.log Z) := by
        rw [hmeq, Real.exp_sub, Real.exp_log hZpos]; field_simp [(hp y).ne']
      rw [this, Real.log_exp]; ring
    have hmlog : Integrable fun y => m y * Real.log (m y / heatKernel s (x - y)) := by
      have := hHm.sub (hmint.const_mul (Real.log Z))
      exact this.congr (ae_of_all _ fun y => (hlogeq y).symm)
    refine ⟨?_, hm0, hm1, hHm, hmlog, ?_⟩
    · have : m = fun y => heatKernel s (x - y) * Real.exp (H y - Real.log Z) := rfl
      rw [this]
      exact hpm.mul (Real.measurable_exp.comp (hH.sub measurable_const))
    · simp_rw [hlogeq]
      rw [integral_sub hHm (hmint.const_mul _), integral_const_mul, hm1, hF]
      ring

end KPZ.Foundations
