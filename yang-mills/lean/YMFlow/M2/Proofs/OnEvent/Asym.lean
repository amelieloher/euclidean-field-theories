module

public import YMFlow.M2.Proofs.OnEvent.EvNorm
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: functions of `β` which are smaller than every power

* `Pb f`: `f` is at most a power of `β`; `Sm f`: `f` is smaller than every power of `β`, for `β ≥ 3`.
* `sm_exp`: `exp(-a (log β)^5/(1+(log β)²))` is smaller than every power.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

/-- `f` is at most a power of `β`. -/
def Pb (f : ℝ → ℝ) : Prop := ∃ a C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 3 ≤ β → |f β| ≤ C * β ^ a

/-- `f` is smaller than every power of `β`. -/
def Sm (f : ℝ → ℝ) : Prop := ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 3 ≤ β → |f β| ≤ C * β ^ (-M)

variable {f g : ℝ → ℝ}

theorem Pb.const (c : ℝ) : Pb fun _ => c := ⟨0, |c|, abs_nonneg _, fun β _ => by simp⟩

theorem Pb.rpow (a : ℝ) : Pb fun β => β ^ a := ⟨a, 1, zero_le_one, fun β h => by
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]⟩

theorem Pb.log : Pb Real.log := ⟨1, 1, zero_le_one, fun β h => by
  have := Lib.Gaussian.one_le_log h
  rw [abs_of_nonneg (by linarith), one_mul, Real.rpow_one]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < β)]⟩

theorem Pb.mul (hf : Pb f) (hg : Pb g) : Pb fun β => f β * g β := by
  obtain ⟨a, C, hC, h⟩ := hf
  obtain ⟨b, C', hC', h'⟩ := hg
  refine ⟨a + b, C * C', mul_nonneg hC hC', fun β hβ => ?_⟩
  have h0 : 0 < β := by linarith
  rw [abs_mul, Real.rpow_add h0]
  calc |f β| * |g β| ≤ (C * β ^ a) * (C' * β ^ b) := mul_le_mul (h β hβ) (h' β hβ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem Pb.add (hf : Pb f) (hg : Pb g) : Pb fun β => f β + g β := by
  obtain ⟨a, C, hC, h⟩ := hf
  obtain ⟨b, C', hC', h'⟩ := hg
  refine ⟨max a b, C + C', add_nonneg hC hC', fun β hβ => ?_⟩
  have h1 : 1 ≤ β := by linarith
  have e1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left a b)) hC
  have e2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right a b)) hC'
  rw [add_mul]
  linarith [abs_add_le (f β) (g β), h β hβ, h' β hβ]

theorem Pb.pow (hf : Pb f) : ∀ n : ℕ, Pb fun β => f β ^ n
  | 0 => by simpa using Pb.const 1
  | n + 1 => by simpa only [pow_succ] using (Pb.pow hf n).mul hf

theorem Pb.logr (a : ℝ) (ha : 0 ≤ a) : Pb fun β => Real.log β ^ a := by
  obtain ⟨C, hC, h⟩ := polylog_le a ha one_pos
  refine ⟨1, C, by linarith, fun β hβ => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [Lib.Gaussian.one_le_log hβ]) _)]
  exact h β hβ

theorem Sm.mono (hf : Sm f) (h : ∀ β, 3 ≤ β → |g β| ≤ |f β|) : Sm g := fun M => by
  obtain ⟨C, hC, h'⟩ := hf M
  exact ⟨C, hC, fun β hβ => (h β hβ).trans (h' β hβ)⟩

theorem Sm.add (hf : Sm f) (hg : Sm g) : Sm fun β => f β + g β := fun M => by
  obtain ⟨C, hC, h⟩ := hf M
  obtain ⟨C', hC', h'⟩ := hg M
  refine ⟨C + C', add_nonneg hC hC', fun β hβ => ?_⟩
  rw [add_mul]
  linarith [abs_add_le (f β) (g β), h β hβ, h' β hβ]

theorem Sm.pb_mul (hg : Sm g) (hf : Pb f) : Sm fun β => f β * g β := fun M => by
  obtain ⟨a, C, hC, h⟩ := hf
  obtain ⟨C', hC', h'⟩ := hg (M + a)
  refine ⟨C * C', mul_nonneg hC hC', fun β hβ => ?_⟩
  have h0 : 0 < β := by linarith
  rw [abs_mul]
  calc |f β| * |g β| ≤ (C * β ^ a) * (C' * β ^ (-(M + a))) :=
        mul_le_mul (h β hβ) (h' β hβ) (abs_nonneg _) (by positivity)
    _ = C * C' * (β ^ a * β ^ (-(M + a))) := by ring
    _ = _ := by rw [← Real.rpow_add h0]; ring_nf

theorem Sm.mul_pb (hg : Sm g) (hf : Pb f) : Sm fun β => g β * f β := by
  simpa only [mul_comm] using hg.pb_mul hf

theorem Sm.sqrt (hf : Sm f) : Sm fun β => Real.sqrt (f β) := fun M => by
  obtain ⟨C, hC, h⟩ := hf (2 * M)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun β hβ => ?_⟩
  have h0 : 0 < β := by linarith
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_sqrt ((le_abs_self _).trans (h β hβ))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hC, show -(2 * M) = -M + -M by ring, Real.rpow_add h0,
    Real.sqrt_mul_self (Real.rpow_nonneg h0.le _)]

theorem sm_exp {a : ℝ} (ha : 0 < a) : Sm fun β => Real.exp (-(a * Real.log β ^ (5 : ℕ)) / (1 + Real.log β ^ 2)) :=
  fun M => by
  refine ⟨Real.exp (|M| * (2 * |M| / a + 1)), (Real.exp_pos _).le, fun β hβ => ?_⟩
  have hl := Lib.Gaussian.one_le_log hβ
  set l := Real.log β with hldef
  have h0 : 0 < β := by linarith
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos h0, ← Real.exp_add, Real.exp_le_exp, ← hldef,
    div_le_iff₀ (by positivity)]
  have hM := le_abs_self M
  have hM0 := abs_nonneg M
  have h2 : 0 ≤ |M| * (2 * |M| / a + 1) := by positivity
  have key : |M| * l ≤ |M| * (2 * |M| / a + 1) + a * l ^ 3 / 2 := by
    rcases le_total l (2 * |M| / a + 1) with h | h
    · have := mul_le_mul_of_nonneg_left h hM0
      have : 0 ≤ a * l ^ 3 / 2 := by positivity
      linarith
    · have h3 : 2 * |M| ≤ a * l := by
        have h4 : 2 * |M| / a ≤ l := by linarith
        rw [div_le_iff₀ ha] at h4; linarith
      have h5 : a * l * l ≤ a * l * l * l := le_mul_of_one_le_right (by positivity) hl
      nlinarith
  have h6 : l * -M ≤ |M| * l := by nlinarith [neg_abs_le M]
  have h7 : a * l ^ 3 / 2 * (1 + l ^ 2) ≤ a * l ^ 5 := by
    have : l ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
    nlinarith
  have h8 : (0 : ℝ) < 1 + l ^ 2 := by positivity
  have h10 : -(a * l ^ 3 / 2) ≤ |M| * (2 * |M| / a + 1) + l * -M := by
    nlinarith [mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ l)]
  have h9 := mul_le_mul_of_nonneg_right h10 h8.le
  linarith

/-- `exp(-a ℓ)` for `ℓ ≥ (log β)^5`. -/
theorem sm_exp' {a : ℝ} (ha : 0 < a) : Sm fun β => Real.exp (-(a * Real.log β ^ (5 : ℕ))) :=
  (sm_exp ha).mono fun β hβ => by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_div, neg_le_neg_iff]
    have := Lib.Gaussian.one_le_log hβ
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg (Real.log β)])

end YMFlow.M2.Proofs.OnEvent
