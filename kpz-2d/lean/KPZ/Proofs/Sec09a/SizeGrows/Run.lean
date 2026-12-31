module

public import KPZ.Defs.Sec09a.Level
import Mathlib.Tactic.Linarith

/-!
# Cut times and averaging at a level

The four cuts of Section 9.3 define five intervals of length
at least two. The middle interval is sampled over an admissible run.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SizeGrowsProof

private theorem levelRun_eq_Ico (N : ℕ) :
    levelRun N = Finset.Ico ((N + 2) / 3) (N / 2 + 1) := by
  ext k
  simp only [levelRun, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem levelRun_isCutRun {N : ℕ} (hN : 64 ≤ N) :
    IsCutRun N ((N + 2) / 3) (levelRun N).card := by
  rw [levelRun_eq_Ico, Nat.card_Ico]
  unfold IsCutRun
  omega

theorem levelRunAverage_eq_runAverage {N : ℕ} (hN : 64 ≤ N) (f : ℕ → ℝ) :
    levelRunAverage N f = runAverage ((N + 2) / 3) (levelRun N).card f := by
  have hc : (levelRun N).card = N / 2 + 1 - (N + 2) / 3 := by
    rw [levelRun_eq_Ico, Nat.card_Ico]
  unfold levelRunAverage runAverage
  congr 1
  congr 1
  rw [hc, levelRun_eq_Ico]
  congr 1
  omega

theorem levelRunAverage_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k ∈ levelRun N, f k ≤ g k) :
    levelRunAverage N f ≤ levelRunAverage N g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem levelRunAverage_add (N : ℕ) (f g : ℕ → ℝ) :
    levelRunAverage N (fun k => f k + g k) = levelRunAverage N f + levelRunAverage N g := by
  simp only [levelRunAverage, Finset.sum_add_distrib, mul_add]

theorem levelRunAverage_const {N : ℕ} (hN : 64 ≤ N) (r : ℝ) :
    levelRunAverage N (fun _ => r) = r := by
  have hc : 0 < (levelRun N).card := by
    rw [levelRun_eq_Ico, Nat.card_Ico]
    omega
  have hr : ((levelRun N).card : ℝ) ≠ 0 := by positivity
  simp only [levelRunAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr,
    one_mul]

private theorem levelRun_bounds {N k : ℕ} (hk : k ∈ levelRun N) : N ≤ 3 * k ∧ 2 * k ≤ N :=
  (Finset.mem_filter.1 hk).2

@[expose] def levelCutTimes (N k s sbar : ℕ) : Fin 6 → ℝ :=
  ![0, ((k - sbar : ℕ) : ℝ), k, ((k + s : ℕ) : ℝ), ((k + s + sbar : ℕ) : ℝ), N]

theorem levelCutTimes_spacing {N k s sbar : ℕ} (hk : k ∈ levelRun N)
    (hs : 4 ≤ s) (hsb : s ≤ sbar) (hN : 16 * sbar ≤ N) :
    ∀ j : Fin 5, levelCutTimes N k s sbar j.castSucc + 2 ≤ levelCutTimes N k s sbar j.succ := by
  obtain ⟨hl, hu⟩ := levelRun_bounds hk
  intro j
  fin_cases j <;> norm_num [levelCutTimes, Fin.castSucc, Fin.succ] <;> exact_mod_cast (by omega)

theorem levelSbar_ge {s : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    s ≤ levelSbar s ℓ := by
  apply Nat.le_floor
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by positivity))

end KPZ.SizeGrowsProof
