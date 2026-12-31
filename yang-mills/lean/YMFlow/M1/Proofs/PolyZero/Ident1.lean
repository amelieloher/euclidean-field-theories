module

public import YMFlow.M1.Proofs.PolyZero.Norm
public import YMFlow.M1.Statements.Step
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Misc.XU3
import YMFlow.Lib.OneStep.OneStep04

/-!
# PolyZero, helper: Borel functions of `V`, bounds on `B(V)`, integrability against `P̃_V`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem s_pos (hβ : 3 ≤ F.βs m) : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _

theorem norm_Bfld_le (hβ : 3 ≤ F.βs m) (V : Field (Torus (F.side (m + 1))) (SU N))
    (f : Link (Torus (F.side (m + 1)))) : ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ D := by
  have hs := s_pos S hβ
  have h0 : 0 ≤ Real.log (F.βs m) ^ D :=
    Real.rpow_nonneg (by linarith [Lib.Misc.one_lt_log hβ]) _
  unfold EventSetting.Bfld
  split_ifs with h
  · have := (S.event V h.1 f h.2).2
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
    exact this
  · simpa using h0

theorem norm_Bfld_le_r (hβ : 3 ≤ F.βs m) (V : Field (Torus (F.side (m + 1))) (SU N))
    (f : Link (Torus (F.side (m + 1)))) : ‖S.Bfld V f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
  refine (norm_Bfld_le S hβ V f).trans ?_
  have hL1 := Lib.Misc.one_lt_log hβ
  have h1 := Real.rpow_le_rpow_of_exponent_le hL1.le (show D ≤ 2 * D + 7 by linarith [S.six_le_D])
  have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg (by linarith) _
  linarith

open Classical in
theorem measurable_Bfld (hL : LogRadius N c₁) : Measurable S.Bfld := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases hc : LinkOfCubeT S.o S.RY e
  · have hw : Measurable (fun V : Field (Torus (F.side (m + 1))) (SU N) => gaugeAct (S.g V) V e) := by
      unfold gaugeAct
      exact (((measurable_pi_apply e.1).comp S.g_meas).mul (measurable_pi_apply e)).mul
        ((measurable_pi_apply e.tgt).comp S.g_meas).inv
    have hl := ((Lib.Misc.measurable_logIte' hL (0 : Lie N)).comp hw).const_smul S.s⁻¹
    have : (fun V : Field (Torus (F.side (m + 1))) (SU N) => S.Bfld V e) = fun V =>
        if V ∈ S.𝒰 then S.s⁻¹ • (fun W : SU N => if absSU W < c₁ then logSU W else (0 : Lie N))
          (gaugeAct (S.g V) V e) else 0 := by
      funext V
      by_cases hV : V ∈ S.𝒰
      · have h1 := (S.event V hV e hc).1
        simp [EventSetting.Bfld, hV, hc, h1]
      · simp [EventSetting.Bfld, hV]
    rw [this]
    exact Measurable.ite S.𝒰_meas hl measurable_const
  · have : (fun V : Field (Torus (F.side (m + 1))) (SU N) => S.Bfld V e) = fun _ => 0 := by
      funext V; simp [EventSetting.Bfld, hc]
    rw [this]; exact measurable_const

theorem integrable_chi_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hβ : 3 ≤ F.βs m) (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ]
    (g : Field (Torus (F.side m)) (Lie N) → E) (hg : Measurable g) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ A, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → ‖g A‖ ≤ M) :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • g (S.Afld p.1 V)) μ := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  refine Integrable.of_bound ?_ M (Filter.Eventually.of_forall fun p => ?_)
  · exact (((Lib.Misc.measurable_chi hL hχ.1.continuous S V).smul
      (hg.comp (Lib.Misc.measurable_Afld hL S V))).comp measurable_fst).aestronglyMeasurable
  · by_cases h0 : S.chi p.1 V = 0
    · simp [h0, hM0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Lib.OneStep.chi_nonneg S hχ _ _)]
      have h1 := hM (S.Afld p.1 V) (fun e he => Lib.Graphs.Afld_tree S hL (by have := K.two_le_N; omega) p.1 V e he)
        (fun e => (Lib.Graphs.norm_Afld_lt S hχ hlog p.1 V h0 e).le)
      calc S.chi p.1 V * ‖g (S.Afld p.1 V)‖ ≤ 1 * M :=
          mul_le_mul (Lib.OneStep.chi_le_one S hχ _ _) h1 (norm_nonneg _) zero_le_one
        _ = M := one_mul M

theorem measurable_Afld_joint (hL : LogRadius N c₁) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.Afld p.1 p.2) :=
  (Lib.Misc.measurable_Ahat hL S).comp (f := fun p : Field (Torus (F.side m)) (SU N) ×
    Field (Torus (F.side (m + 1))) (SU N) => Lib.Misc.Uprime S p.2 p.1)
    (measurable_pi_lambda _ fun e => Lib.Misc.measurable_gaugeLink S e)

theorem measurable_chi_joint (hL : LogRadius N c₁) (hχ : Continuous χ₀) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.chi p.1 p.2) :=
  (Lib.Misc.measurable_chiHat hL hχ S).comp (f := fun p : Field (Torus (F.side m)) (SU N) ×
    Field (Torus (F.side (m + 1))) (SU N) => Lib.Misc.Uprime S p.2 p.1)
    (measurable_pi_lambda _ fun e => Lib.Misc.measurable_gaugeLink S e)

theorem abs_chi_mul_le (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (M : ℝ) (hM0 : 0 ≤ M) (hL : LogRadius N c₁)
    (hM : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
      (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |g A B| ≤ M) :
    |S.chi U V * g (S.Afld U V) (S.Bfld V)| ≤ M := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  by_cases h0 : S.chi U V = 0
  · simp [h0, hM0]
  · rw [abs_mul, abs_of_nonneg (Lib.OneStep.chi_nonneg S hχ _ _)]
    have h1 := hM (S.Afld U V) (S.Bfld V) (fun e he => Lib.Graphs.Afld_tree S hL (by have := K.two_le_N; omega) U V e he)
      (fun e => (Lib.Graphs.norm_Afld_lt S hχ hlog U V h0 e).le) (norm_Bfld_le_r S hβ V)
    calc S.chi U V * |g (S.Afld U V) (S.Bfld V)| ≤ 1 * M :=
        mul_le_mul (Lib.OneStep.chi_le_one S hχ _ _) h1 (abs_nonneg _) zero_le_one
      _ = M := one_mul M

theorem measurable_avg (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (hA : CondLaw.PartA N ε K)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hg : Measurable (fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => g p.1 p.2)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
      (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |g A B| ≤ M) :
    Measurable (fun V => S.avg g V) := by
  let g' : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
      Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun q =>
    S.chi q.1.1 q.2 * g (S.Afld q.1.1 q.2) (S.Bfld q.2)
  have hm : Measurable g' := by
    have h1 : Measurable (fun q : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
        Field (Torus (F.side (m + 1))) (SU N) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    refine ((measurable_chi_joint S hL hχ.1.continuous).comp h1).mul ?_
    exact hg.comp (((measurable_Afld_joint S hL).comp h1).prodMk
      ((measurable_Bfld S hL).comp measurable_snd))
  have := (((hA F m hm1).2.2.2.2.1 g' hm ⟨M, fun q => abs_chi_mul_le S hχ hβ q.1.1 q.2 g M hM0 hL hM⟩).1)
  convert this using 2 with V
  simp [EventSetting.avg, g']

end YMFlow.M1.PolyZero
