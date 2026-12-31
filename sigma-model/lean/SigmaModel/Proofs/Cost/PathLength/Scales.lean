module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Cost.AngleSpeed.ScaleSum

/-!
# Selected path scales (L5041, L5072, L5079, L5089)

Uniform spacing, short-step ratios and the dyadic sum of the local error budgets.
-/

public section

namespace SigmaModel.CostPathLength

open SpinPredictionBounds

/-- The next selected level is within twice the prescribed step size. -/
theorem next_depth {B : ℕ → ℝ} {k : ℕ} (hb : 1 ≤ B k) :
    ((k - costNextLevel B k : ℕ) : ℝ) ≤ 2 * B k ^ (2 / 3 : ℝ) := by
  have hp : 1 ≤ B k ^ (2 / 3 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have hc : 1 ≤ ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by
    exact_mod_cast hp.trans (Nat.le_ceil _)
  have h := Nat.ceil_lt_add_one (show 0 ≤ B k ^ (2 / 3 : ℝ) by positivity)
  unfold costNextLevel
  rw [max_eq_right hc]
  have hsub : k - (k - ⌈B k ^ (2 / 3 : ℝ)⌉₊) ≤ ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by omega
  exact (Nat.cast_le.mpr hsub).trans (by linarith)

/-- All stiffness ratios along a sufficiently short step are bounded, and the
relative change is at most a constant times the inverse cube root. -/
theorem step_ratio {γ : ℝ} (hγ : 0 < γ) :
    ∃ R : ℝ, 1 < R ∧ ∀ (B : ℕ → ℝ) (k : ℕ), R ≤ B k →
      (∀ i ≤ k, B k ≤ B i ∧ B i - B k ≤ 2 * γ * ((k - i : ℕ) : ℝ)) →
      let l := costNextLevel B k
      1 / 2 ≤ B k / B l ∧ B k / B l ≤ 1 ∧
        1 - B k / B l ≤ 4 * γ * B k ^ (-(1 / 3 : ℝ)) ∧
        B l ≤ 2 * B k := by
  refine ⟨max 2 ((4 * γ) ^ 3), by
    exact one_lt_two.trans_le (le_max_left ..), ?_⟩
  intro B k hb hg l
  have hBk : 1 ≤ B k := by linarith [(le_max_left 2 ((4 * γ) ^ 3)).trans hb]
  have hl : l ≤ k := Nat.sub_le .. 
  obtain ⟨hmono, hgap⟩ := hg l hl
  have hp : 0 < B k := by linarith
  have hpl : 0 < B l := hp.trans_le hmono
  have hdepth := next_depth hBk
  have hdiff : B l - B k ≤ 4 * γ * B k ^ (2 / 3 : ℝ) := by
    dsimp [l] at hgap
    nlinarith [mul_le_mul_of_nonneg_left hdepth hγ.le]
  have hroot : 4 * γ ≤ B k ^ (1 / 3 : ℝ) := by
    have hh := Real.rpow_le_rpow (show 0 ≤ (4 * γ) ^ 3 by positivity)
      ((le_max_right 2 ((4 * γ) ^ 3)).trans hb) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 4 * γ)] at hh
    norm_num at hh
    exact hh
  have heq : B k ^ (1 / 3 : ℝ) * B k ^ (2 / 3 : ℝ) = B k := by
    rw [← Real.rpow_add hp]
    norm_num
  have hdouble : B l ≤ 2 * B k := by
    have h := mul_le_mul_of_nonneg_right hroot
      (Real.rpow_nonneg hp.le (2 / 3 : ℝ))
    rw [heq] at h
    linarith
  refine ⟨(le_div_iff₀ hpl).mpr (by linarith),
    (div_le_one hpl).mpr hmono, ?_, hdouble⟩
  calc
    _ = (B l - B k) / B l := by field_simp
    _ ≤ (B l - B k) / B k := div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) hp hmono
    _ ≤ (4 * γ * B k ^ (2 / 3 : ℝ)) / B k :=
      div_le_div_of_nonneg_right hdiff hp.le
    _ = 4 * γ * B k ^ (-(1 / 3 : ℝ)) := by
      have he := Real.rpow_sub hp (2 / 3 : ℝ) 1
      rw [Real.rpow_one] at he
      rw [mul_div_assoc, ← he]
      norm_num

end SigmaModel.CostPathLength
