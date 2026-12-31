module

public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bounds for the weights in Lemma 10.6 of the paper

Changes of the weight `(1 + diam a)^400`, the products of the weights of localised unit tests, and constants in `[0,∞]`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

/-- `(1 + diam a)^400 ≤ D X^400` if `1 + diam a ≤ C X`, with a constant `D` that depends on `C` only. -/
public theorem exists_weight_le (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (m : ℕ) (a : Fin m → Space) (X : ℝ), 1 + configDiam a ≤ C * X → weight a ≤ D * ENNReal.ofReal (X ^ 400) :=
  ⟨_, ENNReal.ofReal_ne_top, fun _ _ _ h => weight_le hC h⟩

/-- The weights of close configurations are comparable. -/
public theorem exists_weight_near : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (m : ℕ) (c a : Fin m → Space), (∀ i, ‖c i - a i‖ ≤ 2) → weight a ≤ D * weight c := by
  obtain ⟨D, hD, h⟩ := exists_weight_le 5 (by norm_num)
  refine ⟨D, hD, fun m c a hca => ?_⟩
  rw [weight_eq c]
  refine h m a _ ?_
  linarith only [configDiam_le_add (by norm_num) hca, configDiam_nonneg c]

/-- `∏ K 1{|c_i - a_i| ≤ 2}` is `K^m` times the indicator that `c` and `a` are close. -/
public theorem prod_nearOne {m : ℕ} (K : ℝ) (c a : Fin m → Space) : ∏ i, ENNReal.ofReal (K * nearOne (a i) (c i)) = ENNReal.ofReal K ^ m * near c a := by
  by_cases h : ∀ i, ‖c i - a i‖ ≤ 2
  · have h1 (i : Fin m) : nearOne (a i) (c i) = 1 := by unfold nearOne; exact ite_eq_left (h i)
    simp only [h1, near_eq_one h, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [near_eq_zero h, mul_zero]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 : nearOne (a i) (c i) = 0 := by unfold nearOne; exact ite_eq_right hi.not_ge
    rw [h1, mul_zero, ENNReal.ofReal_zero]

public theorem lintegral_nearOne (y : Space) : ∫⁻ x, ENNReal.ofReal (nearOne 0 (y + x)) = ballVol := by
  classical
  rw [lintegral_add_left_eq_self (fun x => ENNReal.ofReal (nearOne 0 x)) y]
  have h : (fun x => ENNReal.ofReal (nearOne 0 x)) = (Metric.closedBall (0 : Space) 2).indicator 1 := by
    funext x
    by_cases hx : ‖x‖ ≤ 2 <;> simp [nearOne, hx]
  rw [h, lintegral_indicator_one measurableSet_closedBall, ballVol]

public theorem measurable_nearOne (a : Space) : Measurable (nearOne a) := by
  classical
  unfold nearOne
  exact Measurable.ite (isClosed_le (by fun_prop) continuous_const).measurableSet measurable_const measurable_const

/-- For a function that does not change under common translations, a translation of the second configuration may be moved to the first one. -/
public theorem lintegral_slide {m n : ℕ} (hm : 1 ≤ m) {H : (Fin m → Space) → (Fin n → Space) → ℝ≥0∞}
    (hH : ∀ b, Measurable fun a => H a b) (hinv : ∀ a b (c : Space), H (fun i => a i + c) (fun j => b j + c) = H a b) (b : Fin n → Space) :
    ∫⁻ a, (∫⁻ x : Space, H a fun i => b i + x) ∂pinnedVolume m = ∫⁻ a, H a b := by
  rw [lintegral_eq_pinned hm (hH b)]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  rw [← hinv a _ x]
  simp

/-- A bound with a finite constant in `[0,∞]` is one with a real constant. -/
public theorem ofReal_toReal_mul {D : ℝ≥0∞} (hD : D ≠ ⊤) (x : ℝ≥0∞) : ENNReal.ofReal D.toReal * x = D * x := by rw [ENNReal.ofReal_toReal hD]

end Phi44Eps.Proofs.KernelNorm
