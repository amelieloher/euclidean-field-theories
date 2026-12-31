module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Taylor.Taylor10

/-!
# Stability: kernels of the class (e.class): decay, summable rows, the hypotheses of Statement 4.4
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open scoped ENNReal

theorem cls_entry_le {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) (e e' : Link ℤ) :
    |K e e'| * Real.exp (ν * (ldist e e' : ℝ)) ≤ η⁻¹ := by
  have h1 : ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal η⁻¹ := by
    refine le_trans ?_ h.wnorm_le
    unfold Kern.wnorm
    refine le_trans ?_ (le_iSup _ e)
    refine le_trans ?_ (le_max_left _ _)
    exact ENNReal.le_tsum (f := fun e' => ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞)) e'
  rw [Lib.Misc.enorm_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hη.le)] at h1
  linarith [mul_comm (|K e e'|) (Real.exp (ν * (ldist e e' : ℝ)))]

theorem cls_row_summable {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) (e : Link ℤ) :
    Summable (fun e' => |K e e'| * Real.exp (ν * (ldist e e' : ℝ))) ∧
      ∑' e', |K e e'| * Real.exp (ν * (ldist e e' : ℝ)) ≤ η⁻¹ := by
  have h1 : ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal η⁻¹ := by
    refine le_trans ?_ h.wnorm_le
    unfold Kern.wnorm
    refine le_trans ?_ (le_iSup _ e)
    exact le_max_left _ _
  have h2 : ∀ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (|K e e'| * Real.exp (ν * (ldist e e' : ℝ))) := by
    intro e'
    rw [Lib.Misc.enorm_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  simp only [h2] at h1
  have hne : ∑' e', ENNReal.ofReal (|K e e'| * Real.exp (ν * (ldist e e' : ℝ))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hs : Summable (fun e' => |K e e'| * Real.exp (ν * (ldist e e' : ℝ))) := by
    exact (ENNReal.summable_toReal hne).congr fun e' =>
      ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun e' => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hη.le)).1 h1

theorem cls_wnorm_zero_ne_top {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hν : 0 ≤ ν) :
    K.wnorm 0 ≠ ⊤ := by
  have hle : K.wnorm 0 ≤ K.wnorm ν := by
    unfold Kern.wnorm
    refine iSup_mono fun e => max_le_max ?_ ?_
    · refine ENNReal.tsum_le_tsum fun e' => ?_
      refine mul_le_mul_left ?_ _
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
        have : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
        nlinarith))
    · refine ENNReal.tsum_le_tsum fun e' => ?_
      refine mul_le_mul_left ?_ _
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
        have : (0 : ℝ) ≤ ldist e' e := Nat.cast_nonneg _
        nlinarith))
  exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.wnorm_le) hle

theorem cls_hyp {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) (hν : 0 ≤ ν) :
    Legendre.Hyp η K :=
  ⟨h.isSymm, h.transInv, cls_wnorm_zero_ne_top h hν, Lib.Taylor.cls_vanishesOnGrad h hη,
    fun A => (h.quad_bounds A).1⟩

end YMFlow.M1.Stability
