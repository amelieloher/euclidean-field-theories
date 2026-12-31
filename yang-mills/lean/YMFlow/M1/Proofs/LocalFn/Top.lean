module

public import YMFlow.M1.Proofs.LocalFn.Tele
public import YMFlow.M1.Proofs.LocalFn.Tower
public import YMFlow.M1.Statements.Local
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Poly.Poly01

/-!
# LocalFn, helper: Step 3 of the note, `|E Q(B) - Q(0)| ≤ ‖Q - Q(0)‖°_0 E(1 + |B|)^4`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ}

theorem norm_le_toReal_sup {B : Field ℤ (Lie N)} {C : ℝ} (h : ∀ e, ‖B e‖ ≤ C) (e : Link ℤ) :
    ‖B e‖ ≤ (supNormE B).toReal := by
  have hne : supNormE B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.Misc.supNormE_le h)
  have h1 : ‖B e‖ₑ ≤ supNormE B := le_iSup (fun e => ‖B e‖ₑ) e
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hne] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1

theorem pointwise_top {Q : Poly N 4} (hQ0 : Q.wnorm 0 ≠ ⊤) {B : Field ℤ (Lie N)} {C : ℝ}
    (h : ∀ e, ‖B e‖ ≤ C) :
    ENNReal.ofReal |Q.eval B - Q.const| ≤
      ENNReal.ofReal (Q.wnormNC 0).toReal * (1 + supNormE B) ^ (4 : ℝ) := by
  have hne : supNormE B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.Misc.supNormE_le h)
  have h1 := abs_eval_sub_const_le hQ0 (norm_le_toReal_sup h)
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hne]
  norm_cast

theorem top_bound {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Q : Poly N 4} (hQ0 : Q.wnorm 0 ≠ ⊤) {Bf : α → Field ℤ (Lie N)} (hBm : Measurable Bf)
    {C : ℝ} (hbd : ∀ U e, ‖Bf U e‖ ≤ C) {S : ℝ}
    (hmom : ∫⁻ U, (1 + supNormE (Bf U)) ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal S) :
    0 ≤ S ∧ |(∫ U, Q.eval (Bf U) ∂μ) - Q.const| ≤ (Q.wnormNC 0).toReal * S := by
  have h1le : (1 : ℝ≥0∞) ≤ ∫⁻ U, (1 + supNormE (Bf U)) ^ (4 : ℝ) ∂μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _U, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := lintegral_mono fun U => by
          calc (1 : ℝ≥0∞) = 1 ^ (4 : ℝ) := by simp
            _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by norm_num)
  have hS : 0 ≤ S := by
    by_contra h
    push Not at h
    rw [ENNReal.ofReal_of_nonpos h.le] at hmom
    exact absurd (h1le.trans hmom) (by simp)
  have hm : Measurable fun U => Q.eval (Bf U) := (Lib.Misc.measurable_eval Q).comp hBm
  have hint : Integrable (fun U => Q.eval (Bf U)) μ := by
    refine integrable_of_bdd hm (C := (Q.wnorm 0).toReal * (1 + C) ^ 4) fun U => ?_
    exact Lib.Poly.abs_eval_le hQ0 (hbd U)
  refine ⟨hS, ?_⟩
  have h1 : |(∫ U, Q.eval (Bf U) ∂μ) - Q.const| ≤ ∫ U, |Q.eval (Bf U) - Q.const| ∂μ := by
    have : (∫ U, Q.eval (Bf U) ∂μ) - Q.const = ∫ U, (Q.eval (Bf U) - Q.const) ∂μ := by
      rw [integral_sub hint (integrable_const _)]; simp
    rw [this]
    exact abs_integral_le_integral_abs
  refine h1.trans ?_
  have hmh : Measurable fun U => |Q.eval (Bf U) - Q.const| := (hm.sub measurable_const).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun U => abs_nonneg _)
    hmh.aestronglyMeasurable]
  have h2 : ∫⁻ U, ENNReal.ofReal |Q.eval (Bf U) - Q.const| ∂μ ≤
      ENNReal.ofReal (Q.wnormNC 0).toReal * ENNReal.ofReal S := by
    calc _ ≤ ∫⁻ U, ENNReal.ofReal (Q.wnormNC 0).toReal * (1 + supNormE (Bf U)) ^ (4 : ℝ) ∂μ :=
          lintegral_mono fun U => pointwise_top hQ0 (hbd U)
      _ = ENNReal.ofReal (Q.wnormNC 0).toReal * ∫⁻ U, (1 + supNormE (Bf U)) ^ (4 : ℝ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have h3 : ENNReal.ofReal (Q.wnormNC 0).toReal * ENNReal.ofReal S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono h3 h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal hS]

end YMFlow.M1.LocalFn
