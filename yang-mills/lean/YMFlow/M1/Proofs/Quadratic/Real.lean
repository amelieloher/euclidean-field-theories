module

public import YMFlow.M1.Proofs.Quadratic.Symbol
import YMFlow.Lib.Misc.Misc08

/-!
# Quadratic: elementary real estimates

`|cos t - 1 + t²/2| ≤ 3 t⁴`, `|2 sin(t/2) - t| ≤ |t|³` and the consequences for `s_j = 2 sin(k_j/2)`.
-/

public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

theorem cos_rem (t : ℝ) : |Real.cos t - (1 - t ^ 2 / 2)| ≤ 3 * t ^ 4 := by
  by_cases h : |t| ≤ 1
  · have h1 := Real.cos_bound h
    have h2 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h2] at h1
    have : 0 ≤ t ^ 4 := by positivity
    linarith
  · push Not at h
    have h1 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h2 : 1 ≤ t ^ 2 := by
      have := sq_abs t
      nlinarith [abs_nonneg t]
    have h3 : t ^ 2 ≤ t ^ 4 := by nlinarith
    have h4 : |Real.cos t - (1 - t ^ 2 / 2)| ≤ |Real.cos t| + 1 + t ^ 2 / 2 := by
      have := abs_sub (Real.cos t) (1 - t ^ 2 / 2)
      have h5 : |1 - t ^ 2 / 2| ≤ 1 + t ^ 2 / 2 := by
        rw [abs_le]; constructor <;> nlinarith
      linarith
    nlinarith

theorem sv_le (t : ℝ) : |2 * Real.sin (t / 2)| ≤ |t| := by
  have := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_mul, abs_two]
  rw [abs_div, abs_two] at this
  linarith

theorem sv_sub_le (t : ℝ) : |2 * Real.sin (t / 2) - t| ≤ |t| ^ 3 := by
  by_cases h : |t| ≤ 2
  · have hx : |t / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
    have h1 := Real.sin_bound hx
    set x := t / 2 with hxdef
    have ht : t = 2 * x := by rw [hxdef]; ring
    have hax : 0 ≤ |x| := abs_nonneg x
    have h2 : |x| ^ 5 ≤ |x| ^ 3 := by
      have : |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      rw [this]
      have : |x| ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hax 3]
    have h3 : |x ^ 3| = |x| ^ 3 := abs_pow x 3
    have h4 : |Real.sin x - x| ≤ |x| ^ 3 / 5 := by
      have h0 : 0 ≤ |x| ^ 3 := by positivity
      have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - (x ^ 3 / 6) := by ring
      rw [e]
      have h5 := abs_sub (Real.sin x - (x - x ^ 3 / 6)) (x ^ 3 / 6)
      rw [abs_div, h3] at h5
      norm_num at h5
      linarith
    have h5 : 2 * Real.sin x - t = 2 * (Real.sin x - x) := by rw [ht]; ring
    rw [h5, abs_mul, abs_two, ht, abs_mul, abs_two]
    have : |x| ^ 3 ≥ 0 := by positivity
    nlinarith
  · push Not at h
    have h1 := sv_le t
    have : |2 * Real.sin (t / 2) - t| ≤ |2 * Real.sin (t / 2)| + |t| := abs_sub _ _
    have h3 : 4 ≤ |t| ^ 2 := by nlinarith
    nlinarith [abs_nonneg t]

theorem sv_abs_le (k : Dir → ℝ) (a : Dir) : |sv k a| ≤ kEuc k :=
  (sv_le (k a)).trans (Lib.Misc.abs_le_kEuc k a)

theorem sv_sub_abs_le (k : Dir → ℝ) (a : Dir) : |sv k a - k a| ≤ kEuc k ^ 3 :=
  (sv_sub_le (k a)).trans (by gcongr; exact Lib.Misc.abs_le_kEuc k a)

theorem svsv_sub_le (k : Dir → ℝ) (a b : Dir) : |sv k a * sv k b - k a * k b| ≤ 2 * kEuc k ^ 4 := by
  have h1 := sv_sub_abs_le k a
  have h2 := sv_sub_abs_le k b
  have h3 := sv_abs_le k a
  have h4 := sv_abs_le k b
  have h5 := Lib.Misc.abs_le_kEuc k a
  have h6 := Lib.Misc.abs_le_kEuc k b
  have e : sv k a * sv k b - k a * k b = (sv k a - k a) * sv k b + k a * (sv k b - k b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := Lib.Misc.kEuc_nonneg k
  calc |sv k a - k a| * |sv k b| + |k a| * |sv k b - k b| ≤ kEuc k ^ 3 * kEuc k + kEuc k * kEuc k ^ 3 := by
        gcongr
    _ = 2 * kEuc k ^ 4 := by ring

end YMFlow.M1.Quadratic
