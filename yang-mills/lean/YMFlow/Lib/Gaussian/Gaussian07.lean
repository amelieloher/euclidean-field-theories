module

public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Misc.Misc11

/-!
# YMFlow.Lib.Gaussian.Gaussian07

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Maxwell.Gauss`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory Set Filter Topology
open YMFlow

/-- The model `I(k) = (k₀²+k₁²)|k|^{-2} e^{-|k|²}` (`0` at `k = 0`). -/
def Imod (k : Dir → ℝ) : ℝ := (k 0 ^ 2 + k 1 ^ 2) / YMFlow.Lib.Misc.sqn k * Real.exp (-YMFlow.Lib.Misc.sqn k)

theorem continuous_qr : Continuous YMFlow.Lib.Misc.sqn := by unfold YMFlow.Lib.Misc.sqn; fun_prop

theorem num_le_qr (k : Dir → ℝ) : k 0 ^ 2 + k 1 ^ 2 ≤ YMFlow.Lib.Misc.sqn k := by
  unfold YMFlow.Lib.Misc.sqn
  rw [Fin.sum_univ_four]
  nlinarith [sq_nonneg (k 2), sq_nonneg (k 3)]

theorem exp_neg_qr (k : Dir → ℝ) (t : ℝ) : Real.exp (-t * YMFlow.Lib.Misc.sqn k) = ∏ α, Real.exp (-t * k α ^ 2) := by
  unfold YMFlow.Lib.Misc.sqn
  rw [Finset.mul_sum, Real.exp_sum]

theorem integrable_exp_neg_qr : Integrable fun k : Dir → ℝ => Real.exp (-YMFlow.Lib.Misc.sqn k) := by
  have h : (fun k : Dir → ℝ => Real.exp (-YMFlow.Lib.Misc.sqn k)) = fun k => ∏ α, Real.exp (-1 * k α ^ 2) := by
    funext k; rw [← exp_neg_qr, neg_one_mul]
  rw [h, volume_pi]
  exact Integrable.fintype_prod (f := fun _ s => Real.exp (-1 * s ^ 2)) fun _ =>
    integrable_exp_neg_mul_sq one_pos

theorem measurable_Imod : Measurable Imod := by
  unfold Imod
  have hq : Measurable YMFlow.Lib.Misc.sqn := continuous_qr.measurable
  fun_prop

theorem Imod_nonneg (k : Dir → ℝ) : 0 ≤ Imod k :=
  mul_nonneg (div_nonneg (by positivity) (YMFlow.Lib.Misc.sqn_nonneg k)) (Real.exp_pos _).le

theorem Imod_le (k : Dir → ℝ) : Imod k ≤ Real.exp (-YMFlow.Lib.Misc.sqn k) := by
  unfold Imod
  have h1 : (k 0 ^ 2 + k 1 ^ 2) / YMFlow.Lib.Misc.sqn k ≤ 1 := by
    rcases (YMFlow.Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
    · rw [div_le_one h]; exact num_le_qr k
    · rw [← h, div_zero]; norm_num
  calc (k 0 ^ 2 + k 1 ^ 2) / YMFlow.Lib.Misc.sqn k * Real.exp (-YMFlow.Lib.Misc.sqn k) ≤ 1 * Real.exp (-YMFlow.Lib.Misc.sqn k) := by
        gcongr
    _ = _ := one_mul _

theorem integrable_Imod : Integrable Imod :=
  integrable_exp_neg_qr.mono' measurable_Imod.aestronglyMeasurable
    (Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Imod_nonneg k)]; exact Imod_le k)

end YMFlow.Lib.Gaussian
