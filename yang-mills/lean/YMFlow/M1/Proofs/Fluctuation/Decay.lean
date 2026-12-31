module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart11

/-!
# Exponential sums over links and the weighted norm (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## From sums in `[0,∞]` to real sums -/

/-! ## Exponential sums -/

/-- Kernels with exponential decay are Schur kernels. -/
theorem rowB_of_decay {X : Kern} {a C : ℝ} (ha : 0 < a)
    (hX : ∀ e e', |X e e'| ≤ C * Real.exp (-a * ldist e e')) : Lib.Misc.RowB X (C * (4 * Lib.SUChart.expSum a)) :=
  fun e => by
    obtain ⟨hs, he⟩ := Lib.SUChart.link_exp_sum a ha e
    have h1 : Summable fun e' => |X e e'| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hX e) (hs.mul_left C)
    refine ⟨h1, (Summable.tsum_le_tsum (hX e) h1 (hs.mul_left C)).trans (le_of_eq ?_)⟩
    rw [tsum_mul_left, he]

theorem colB_of_decay {X : Kern} {a C : ℝ} (ha : 0 < a)
    (hX : ∀ e e', |X e e'| ≤ C * Real.exp (-a * ldist e e')) : Lib.Misc.RowB (Lib.Misc.ktr X) (C * (4 * Lib.SUChart.expSum a)) :=
  rowB_of_decay ha fun e e' => by
    simp only [Lib.Misc.ktr]; rw [ldist_comm]; exact hX e' e

/-- Convolution of two exponentials: `Σ_{e'} e^{-a|e-e'|} e^{-a|e'-e''|} ≤ 4 S(a/2) e^{-a|e-e''|/2}`. -/
theorem conv_exp (a : ℝ) (ha : 0 < a) (e e'' : Link ℤ) :
    Summable (fun e' => Real.exp (-a * ldist e e') * Real.exp (-a * ldist e' e'')) ∧
      ∑' e', Real.exp (-a * ldist e e') * Real.exp (-a * ldist e' e'') ≤
        4 * Lib.SUChart.expSum (a / 2) * Real.exp (-(a / 2) * ldist e e'') := by
  have hpt : ∀ e', Real.exp (-a * ldist e e') * Real.exp (-a * ldist e' e'') ≤
      Real.exp (-(a / 2) * ldist e e'') * Real.exp (-(a / 2) * ldist e e') := by
    intro e'
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := Lib.Misc.ldist_triangle e e' e''
    have h' : (ldist e e'' : ℝ) ≤ ldist e e' + ldist e' e'' := by exact_mod_cast h
    have h0 : (0 : ℝ) ≤ ldist e' e'' := Nat.cast_nonneg _
    nlinarith
  obtain ⟨hs, he⟩ := Lib.SUChart.link_exp_sum (a / 2) (by positivity) e
  have hs2 := hs.mul_left (Real.exp (-(a / 2) * ldist e e''))
  have h1 : Summable (fun e' => Real.exp (-a * ldist e e') * Real.exp (-a * ldist e' e'')) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hs2
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hs2).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, he]; ring

end YMFlow.M1.Fluctuation
