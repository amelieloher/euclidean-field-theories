module

public import SigmaModel.Defs.Step.Prefix
import Mathlib.Tactic.FieldSimp

/-! Rectangular admission from the geometric side bounds (L5149–L5150). -/

public section

namespace SigmaModel.MobNested

/-- The side at level i in units of its lattice spacing. -/
theorem side_ratio {L t j i : ℕ} [NeZero L] (hi : i ≤ j) :
    (towerSide L t j 0 : ℝ) / (L : ℝ) ^ i = (L : ℝ) ^ (j - i) * t := by
  unfold towerSide
  simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
  have he : (L : ℝ) ^ j = (L : ℝ) ^ (j - i) * (L : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [he]
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

/-- Long microscopic sides give admission of the corresponding rectangular prefix. -/
theorem rect_prefix_of_long {n L t w j : ℕ} [NeZero L] [NeZero t] [NeZero w]
    {φ : ℝ → ℝ} {K : StepRules} {s : StepScales n} {A C : ℝ}
    (hgrid : K.grid = fun _ => ordinaryGrid φ L) (hj : j ≤ s.N) (hAC : A ≤ C)
    (hlong : ∀ i ≤ j, C * s.M i ≤ (towerSide L t j 0 : ℝ) / (L : ℝ) ^ i ∧
      C * s.M i ≤ (towerSide L w j 0 : ℝ) / (L : ℝ) ^ i) :
    (rectChain (towerSide L t j) (towerSide L w j)).IsAdmitted K.grid s A j := by
  rw [hgrid]
  apply rectChain_isAdmitted φ L t w j s A hj
  intro i hi
  obtain ⟨ht, hw⟩ := hlong i hi
  rw [side_ratio hi] at ht hw
  have h := mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg (α := ℝ) (s.M i))
  exact ⟨h.trans ht, h.trans hw⟩

end SigmaModel.MobNested
