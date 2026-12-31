module

public import SigmaModel.Proofs.Mob.RadialReduction.Scales

/-! L5188–L5191 and L5237–L5240. Strength comparison on the reference interval. -/

public section

namespace SigmaModel.MobRadialReduction

open SpinPredictionBounds

theorem reference_interval_distance {L i shift : ℕ} {M b : ℝ}
    (hL : 2 ≤ L) (hM : 0 ≤ M) (hb : 1 ≤ Real.log b) :
    let l := i-⌈M*Real.log b/Real.log L⌉₊
    ∀ u, l ≤ u → u ≤ i+shift →
    ((i-u:ℕ):ℝ)+((u-i:ℕ):ℝ) ≤ (M/Real.log L+1+shift)*Real.log b := by
  intro l u hlu hu
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have h₁ : 0 ≤ M/Real.log L := div_nonneg hM hlogL.le
  have h₂ : 0 ≤ Real.log b := by linarith
  by_cases hui : u ≤ i
  · rw [Nat.sub_eq_zero_of_le hui,Nat.cast_zero,add_zero]
    have hh : i-u ≤ ⌈M*Real.log b/Real.log L⌉₊ := by dsimp [l] at hlu; omega
    calc
      _ ≤ (⌈M*Real.log b/Real.log L⌉₊:ℝ) := by exact_mod_cast hh
      _ ≤ M*Real.log b/Real.log L+1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ _ := by
        rw [mul_comm M, mul_div_assoc]
        nlinarith only [hb,mul_nonneg (Nat.cast_nonneg (α := ℝ) shift) h₂]
  · have hiu : i ≤ u := by omega
    rw [Nat.sub_eq_zero_of_le hiu,Nat.cast_zero,zero_add]
    have hh : u-i ≤ shift := by omega
    calc
      _ ≤ (shift:ℝ) := by exact_mod_cast hh
      _ ≤ _ := by
        nlinarith only [hb,mul_nonneg h₁ h₂,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) shift) (sub_nonneg.mpr hb)]

end SigmaModel.MobRadialReduction
