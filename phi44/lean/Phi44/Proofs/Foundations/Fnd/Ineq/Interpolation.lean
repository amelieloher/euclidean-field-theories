module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second-difference interpolation estimate used at paper line 938. -/

public section

namespace Phi44.Proofs

open Set

private theorem taylorError {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {B : ℝ}
    (hB : ∀ x, |iteratedDeriv 3 f x| ≤ B) (x s : ℝ) (hs : s ≠ 0) :
    |f (x + s) - (f x + s * iteratedDeriv 1 f x + s ^ 2 / 2 * iteratedDeriv 2 f x)| ≤
      B * |s| ^ 3 / 6 := by
  have hx : x ≠ x + s := by intro h; apply hs; linarith
  have hwithin (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k f (uIcc x (x + s)) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (hf.contDiffAt.of_le (by exact_mod_cast hk)) left_mem_uIcc
  obtain ⟨y, _, hy⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hf.contDiffOn
  have hpoly : taylorWithinEval f 2 (uIcc x (x + s)) x (x + s) =
      f x + s * iteratedDeriv 1 f x + s ^ 2 / 2 * iteratedDeriv 2 f x := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    norm_num [smul_eq_mul, hwithin]
    left
    ring
  rw [hpoly] at hy
  rw [hy, add_sub_cancel_left, abs_div, abs_mul, abs_pow]
  norm_num
  gcongr
  exact hB y

private theorem secondDifferenceBound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {A B : ℝ}
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |iteratedDeriv 3 f x| ≤ B)
    (x t : ℝ) (ht : 0 < t) :
    |iteratedDeriv 2 f x| * t ^ 2 ≤ 4 * A + B * t ^ 3 / 3 := by
  have hp := taylorError hf hB x t ht.ne'
  have hm := taylorError hf hB x (-t) (neg_ne_zero.mpr ht.ne')
  rw [abs_of_pos ht] at hp
  rw [abs_neg, abs_of_pos ht] at hm
  rw [← abs_of_pos (pow_pos ht 2), ← abs_mul]
  apply abs_le.mpr
  have h₁ := abs_le.mp (hA (x + t))
  have h₂ := abs_le.mp (hA (x + -t))
  have h₃ := abs_le.mp (hA x)
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hp₁, hp₂, hm₁, hm₂]

theorem landauKolmogorov : LandauKolmogorov.Stmt := by
  refine ⟨5, ?_⟩
  intro f A B hf hA hB x
  have ha : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB x)
  rcases ha.eq_or_lt with h | ha
  · have hf₀ : f = 0 := by
      funext y
      exact abs_eq_zero.mp (le_antisymm ((hA y).trans_eq h.symm) (abs_nonneg _))
    subst A
    rw [hf₀]
    norm_num [iteratedDeriv_succ]
  rcases hb.eq_or_lt with h | hb
  · subst B
    have hz : |iteratedDeriv 2 f x| = 0 := by
      by_contra hn
      have hd := lt_of_le_of_ne (abs_nonneg (iteratedDeriv 2 f x)) (Ne.symm hn)
      let t := 4 * A / |iteratedDeriv 2 f x| + 1
      have ht₁ : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (by positivity) (abs_nonneg _))
      have ht : 0 < t := zero_lt_one.trans_le ht₁
      have hs := secondDifferenceBound hf hA hB x t ht
      have hlt : 4 * A < |iteratedDeriv 2 f x| * t := by
        dsimp [t]
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd.ne']
        linarith
      have hsq : t ≤ t ^ 2 := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
      have := hlt.trans_le (mul_le_mul_of_nonneg_left hsq hd.le)
      linarith only [hs, this]
    rw [hz]
    norm_num
  let a := A ^ (1 / 3 : ℝ)
  let b := B ^ (1 / 3 : ℝ)
  have ha₀ : 0 < a := Real.rpow_pos_of_pos ha _
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hb _
  have ha₃ : a ^ 3 = A := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  have hb₃ : b ^ 3 = B := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num
  have hb₂ : b ^ 2 = B ^ (2 / 3 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num
  have hs := secondDifferenceBound hf hA hB x (a / b) (div_pos ha₀ hb₀)
  rw [← ha₃, ← hb₃, div_pow, div_pow] at hs
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hb₀.ne')] at hs
  rw [← hb₂]
  change |iteratedDeriv 2 f x| ≤ 5 * a * b ^ 2
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hb₀ 2)] at hs
  apply le_of_mul_le_mul_right _ (pow_pos ha₀ 2)
  calc
    _ ≤ (4 * a ^ 3 + a ^ 3 / 3) * b ^ 2 := hs
    _ ≤ (5 * a ^ 3) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg ha₀.le 3]) (sq_nonneg _)
    _ = _ := by ring

end Phi44.Proofs
