module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart07

/-!
# YMFlow.Lib.Laplace.Laplace04

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.ThirdGauge.Setup`
- `YMFlow.M2.Proofs.PertStep.Maxwell`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Region`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem qOf_nonneg (K : ℝ) : 0 ≤ qOf K := by
  have : 0 < Real.log (Real.log 3) := Real.log_pos (by linarith [YMFlow.Lib.Misc.log_three_gt])
  unfold qOf
  exact div_nonneg (Real.log_nonneg (le_max_right _ _)) this.le

theorem le_log_rpow {β : ℝ} (hβ : 3 ≤ β) (K : ℝ) {q : ℝ} (hq : qOf K ≤ q) : K ≤ Real.log β ^ q := by
  have hl3 : 1 < Real.log 3 := by linarith [YMFlow.Lib.Misc.log_three_gt]
  have hll : 0 < Real.log (Real.log 3) := Real.log_pos hl3
  have hq0 : 0 ≤ q := (qOf_nonneg K).trans hq
  have hL : Real.log 3 ≤ Real.log β := Real.log_le_log (by norm_num) hβ
  calc K ≤ max K 1 := le_max_left _ _
    _ = Real.exp (Real.log (max K 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (Real.log (Real.log 3) * q) := by
        apply Real.exp_le_exp.2
        have := (div_le_iff₀ hll).1 hq
        linarith
    _ = Real.log 3 ^ q := (Real.rpow_def_of_pos (by linarith) q).symm
    _ ≤ Real.log β ^ q := Real.rpow_le_rpow (by linarith) hL hq0

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

/-- **The Maxwell coefficient is unique.** -/
theorem hasMaxwell_unique {K : Kern} {π₁ π₂ : ℝ} (h₁ : K.HasMaxwell π₁) (h₂ : K.HasMaxwell π₂) :
    π₁ = π₂ := by
  obtain ⟨-, C, hC⟩ := h₁
  obtain ⟨-, A, hA⟩ := h₂
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → |π₂ - π₁| ≤ 4 * (|C| + |A|) * t := by
    intro t ht0 ht1
    have e1 := YMFlow.Lib.Misc.norm_entry_le_mnorm (K.symbolK (te0 t) - (π₁ : ℂ) • symbolK0 (te0 t)) 1 1
    have e2 := hC (te0 t)
    have e3 := YMFlow.Lib.Misc.norm_entry_le_mnorm (K.symbolK (te0 t) - (π₂ : ℂ) • symbolK0 (te0 t)) 1 1
    have e3' := hA (te0 t)
    rw [kEuc_te0, abs_of_pos ht0] at e2 e3'
    have e4 : (((π₂ - π₁ : ℝ)) : ℂ) * symbolK0 (te0 t) 1 1 =
        (K.symbolK (te0 t) 1 1 - (π₁ : ℂ) * symbolK0 (te0 t) 1 1) -
          (K.symbolK (te0 t) 1 1 - (π₂ : ℂ) * symbolK0 (te0 t) 1 1) := by
      push_cast; ring
    have e5 : ‖(((π₂ - π₁ : ℝ)) : ℂ) * symbolK0 (te0 t) 1 1‖ ≤ (|C| + |A|) * t ^ 3 := by
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      have e6 : ‖K.symbolK (te0 t) 1 1 - (π₁ : ℂ) * symbolK0 (te0 t) 1 1‖ ≤ C * t ^ 3 := by
        refine le_trans ?_ e2
        simpa using e1
      have e7 : ‖K.symbolK (te0 t) 1 1 - (π₂ : ℂ) * symbolK0 (te0 t) 1 1‖ ≤ A * t ^ 3 := by
        refine le_trans ?_ e3'
        simpa using e3
      have : 0 ≤ t ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) this,
        mul_le_mul_of_nonneg_right (le_abs_self A) this]
    rw [norm_mul, symbolK0_te0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at e5
    have hs : t / 4 ≤ Real.sin (t / 2) := by
      have h1 := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith [Real.two_le_pi])
      have h2 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_le_four]
      have h3 : 0 ≤ t / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have hq : t ^ 2 / 4 ≤ |(2 * Real.sin (t / 2)) ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have : 0 ≤ t / 4 := by linarith
      nlinarith [mul_le_mul hs hs this (by linarith)]
    have h6 : |π₂ - π₁| * (t ^ 2 / 4) ≤ (|C| + |A|) * t ^ 3 :=
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans e5
    have ht2 : 0 < t ^ 2 := by positivity
    have h7 : |π₂ - π₁| * t ^ 2 ≤ (4 * (|C| + |A|) * t) * t ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 ht2
  have := YMFlow.Lib.Misc.small_of_forall |π₂ - π₁| (4 * (|C| + |A|)) (by positivity) key
  have h0 : |π₂ - π₁| = 0 := le_antisymm this (abs_nonneg _)
  linarith [abs_eq_zero.1 h0]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}

theorem continuousOn_logT (H : HaarChart N) {b : ℕ} {L : ℕ+} {ε' : ℝ} (hε : 0 ≤ ε') (hr : 2 * ε' < H.r)
    (hlog : ∀ V : SU N, absSU V ≤ ε' → ∃ X : Lie N, ‖X‖ ≤ 2 * ε' ∧ expSU X = V) :
    ∃ Lg : (FreeT b L → SU N) → Field (Torus L) (Lie N),
      ContinuousOn Lg {x | ∀ f, absSU (x f) ≤ ε'} ∧
      ∀ x ∈ {x : FreeT b L → SU N | ∀ f, absSU (x f) ≤ ε'},
        (∀ e, ‖Lg x e‖ ≤ 2 * ε') ∧ expField (Lg x) = YMFlow.Lib.Resolvent.treeExt b L x := by
  refine ⟨fun x e => if h : inTreeT b e then 0 else H.inv ((x ⟨e, h⟩ : SU N) : Matrix (Fin N) (Fin N) ℂ),
    ?_, ?_⟩
  · refine continuousOn_pi.2 fun e => ?_
    by_cases he : inTreeT b e
    · simp only [he, dif_pos]; exact continuousOn_const
    · simp only [he, dif_neg, not_false_eq_true]
      intro x hx
      obtain ⟨X, hX, hXe⟩ := hlog _ (hx ⟨e, he⟩)
      have hXb : X ∈ ball (0 : Lie N) H.r := by
        rw [mem_ball, dist_zero_right]; linarith
      have hca : ContinuousAt H.inv ((x ⟨e, he⟩ : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
        rw [← hXe]; exact (H.inv_smooth X hXb).continuousAt
      have hc : Continuous fun x : FreeT b L → SU N =>
          ((x ⟨e, he⟩ : SU N) : Matrix (Fin N) (Fin N) ℂ) :=
        continuous_subtype_val.comp (continuous_apply (⟨e, he⟩ : FreeT b L))
      exact ContinuousAt.comp_continuousWithinAt (f := fun x : FreeT b L → SU N =>
        ((x ⟨e, he⟩ : SU N) : Matrix (Fin N) (Fin N) ℂ)) hca hc.continuousWithinAt
  · intro x hx
    have key : ∀ f : FreeT b L, ‖H.inv ((x f : SU N) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ε' ∧
        expSU (H.inv ((x f : SU N) : Matrix (Fin N) (Fin N) ℂ)) = x f := by
      intro f
      obtain ⟨X, hX, hXe⟩ := hlog _ (hx f)
      have hXb : X ∈ ball (0 : Lie N) H.r := by
        rw [mem_ball, dist_zero_right]; linarith
      rw [← hXe]
      show ‖H.inv (expSU X : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ε' ∧
        expSU (H.inv (expSU X : Matrix (Fin N) (Fin N) ℂ)) = expSU X
      rw [H.inv_left X hXb]; exact ⟨hX, rfl⟩
    refine ⟨fun e => ?_, funext fun e => ?_⟩
    · by_cases he : inTreeT b e
      · simp only [he, dif_pos, norm_zero]
        linarith
      · simp only [he, dif_neg, not_false_eq_true]
        exact (key ⟨e, he⟩).1
    · by_cases he : inTreeT b e
      · simp [expField, YMFlow.Lib.Resolvent.treeExt, he, YMFlow.Lib.SUChart.expSU_zero']
      · simp only [expField, YMFlow.Lib.Resolvent.treeExt, he, dif_neg, not_false_eq_true]
        exact (key ⟨e, he⟩).2

end YMFlow.Lib.Laplace
