module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Torus.Torus03

/-!
# YMFlow.Lib.Laplace.RO1

Library subject `Laplace`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceAsymp.LogCum`: `log_taylor`, `coef_zero`, `abstract_log` (`-log(1 + w)` for `w = Σ_{j=1}^n s^j μ_j + O(s^{n+1})`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open Finset
open YMFlow.Lib.Torus

/-- The Taylor bound of `-log(1+u)` for `|u| ≤ 1/2`. -/
theorem log_taylor (n : ℕ) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |-Real.log (1 + u) - ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) * u ^ v| ≤ 2 * |u| ^ (n + 1) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) n
  rw [abs_neg, sub_neg_eq_add] at h
  have hs : ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) * u ^ v =
      ∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow u]
    ring
  rw [hs, show -Real.log (1 + u) - ∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) =
    -(∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 + u)) by ring, abs_neg]
  refine h.trans ?_
  have h1 : 1 / 2 ≤ 1 - |u| := by linarith
  rw [div_le_iff₀ (by linarith)]
  have h2 : 0 ≤ |u| ^ (n + 1) := by positivity
  nlinarith

theorem coef_zero (n : ℕ) (g : ∀ v : ℕ, (Fin v → ℕ) → ℝ) :
    ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) * compSum (Fin v) n 0 (g v) = 0 := by
  refine sum_eq_zero fun v _ => ?_
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · subst h0; simp
  · have : Nonempty (Fin v) := ⟨⟨0, h0⟩⟩
    rw [compSum_zero_of_nonempty, mul_zero]

/-- **`-log(1 + w)`**, `w = Σ_{j=1}^n s^j μ_j + O(s^{n+1})`, to order `n`, with the coefficients
`c_m` of `comp_trunc`. -/
theorem abstract_log (n : ℕ) : ∃ Cc : ℝ, ∀ (A s w : ℝ) (μ c : ℕ → ℝ), 1 ≤ A → 0 ≤ s → s ≤ 1 →
    (n + 1) * s * A ≤ 1 / 2 → (∀ j ∈ Icc 1 n, |μ j| ≤ A) →
    |w - ∑ j ∈ Icc 1 n, s ^ j * μ j| ≤ s ^ (n + 1) * A →
    (∀ m ≤ n, ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) *
      compSum (Fin v) n m (fun js => ∏ i, μ (js i)) = c m) →
    0 < 1 + w ∧ |-Real.log (1 + w) - ∑ m ∈ Icc 1 n, s ^ m * c m| ≤
      Cc * s ^ (n + 1) * A ^ ((n + 1) * (n + 1)) := by
  obtain ⟨Cc, hCc⟩ := comp_trunc n (fun v => (-1) ^ v / (v : ℝ)) (fun u => -Real.log (1 + u)) (1 / 2) 2
    (log_taylor n)
  refine ⟨Cc, fun A s w μ c hA hs0 hs1 hsA hμ hw hc => ?_⟩
  have hp : |∑ j ∈ Icc 1 n, s ^ j * μ j| ≤ n * s * A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Icc 1 n, |s ^ j * μ j| ≤ ∑ _j ∈ Icc 1 n, s * A := sum_le_sum fun j hj => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
          have hj1 : j ≠ 0 := by simp only [mem_Icc] at hj; omega
          exact mul_le_mul (pow_le_of_le_one hs0 hs1 hj1) (hμ j hj) (abs_nonneg _) hs0
      _ = n * s * A := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hsn : s ^ (n + 1) * A ≤ s * A :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hs0 hs1 (Nat.succ_ne_zero n)) (by linarith)
  have hwb : |w| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub w (∑ j ∈ Icc 1 n, s ^ j * μ j)
    have h2 : (n : ℝ) * s * A + s * A = (n + 1) * s * A := by ring
    linarith
  have hw0 : 0 < 1 + w := by linarith [neg_abs_le w]
  refine ⟨hw0, ?_⟩
  have h := hCc A s w μ hA hs0 hs1 hμ hw hwb
  have hsum : ∑ m ∈ range (n + 1), s ^ m * ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) *
      compSum (Fin v) n m (fun js => ∏ i, μ (js i)) = ∑ m ∈ Icc 1 n, s ^ m * c m := by
    rw [YMFlow.Lib.Series.sum_range_Icc]
    have h0 := coef_zero n (fun v js => ∏ i : Fin v, μ (js i))
    rw [h0, mul_zero, zero_add]
    refine sum_congr rfl fun m hm => ?_
    rw [hc m (by simp only [mem_Icc] at hm; omega)]
  rw [hsum] at h
  exact h

end YMFlow.Lib.Laplace
