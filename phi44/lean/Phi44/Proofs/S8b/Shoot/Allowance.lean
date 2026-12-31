module

public import Phi44.Proofs.S8b.Shoot.Scales
import Mathlib.Algebra.Order.Field.GeomSum

/-! The wall allowance grows exactly by the square of the blocking
factor. Its contributions to the shooting recurrences are summable
(paper lines 2254, 2278 and 2308–2314). -/

namespace Phi44.Proofs

open Finset

/-- The allowance fixed at the terminal level, as in line 2254. -/
@[expose] public noncomputable def shootAllowance (b : ℕ) (g A : ℝ) (i k : ℕ) : ℝ :=
  A * couplingScale g i * (b : ℝ) ^ (2 * ((k : ℤ) - i))

public theorem shooting_allowance_succ {b : ℕ} (hb : b ≠ 0) (g A : ℝ) (i k : ℕ) :
    shootAllowance b g A i (k + 1) = (b : ℝ) ^ 2 * shootAllowance b g A i k := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  unfold shootAllowance
  rw [show 2 * (((k + 1 : ℕ) : ℤ) - i) = 2 * ((k : ℤ) - i) + 2 by push_cast; ring,
    zpow_add₀ hb']
  norm_cast
  ring

private theorem shooting_allowance_geom {b i k : ℕ} (hb : 1 < b) (hk : k ≤ i) (g A : ℝ) :
    shootAllowance b g A i k = A * couplingScale g i * ((b : ℝ) ^ 2)⁻¹ ^ (i - k) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  unfold shootAllowance
  congr 1
  rw [show 2 * ((k : ℤ) - i) = -(((i - k) * 2 : ℕ) : ℤ) by push_cast [Nat.cast_sub hk]; ring,
    zpow_neg, zpow_natCast, pow_mul' (b : ℝ) (i - k) 2, inv_pow]

/-- At every retained level the allowance is nonnegative and no larger
than the phase amplitude times the comparison scale. -/
public theorem shooting_allowance_bounds {b i k : ℕ} (hb : 1 < b) (hk : k ≤ i)
    {g A : ℝ} (hg : 0 < g) (hA : 0 ≤ A) :
    0 ≤ shootAllowance b g A i k ∧ shootAllowance b g A i k ≤ A * couplingScale g k := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  let r := ((b : ℝ) ^ 2)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_lt hb'))
  have hpos := (shooting_couplingScale_pos hg i).le
  rw [shooting_allowance_geom hb hk]
  exact ⟨mul_nonneg (mul_nonneg hA hpos) (pow_nonneg hr.le _),
    (mul_le_of_le_one_right (mul_nonneg hA hpos) (pow_le_one₀ hr.le hr₁)).trans
      (mul_le_mul_of_nonneg_left (shooting_couplingScale_antitone hg hk) hA)⟩

/-- Geometric allowance sums, including the sum divided by any coupling
bounded below by the comparison scale. -/
public theorem shooting_allowance_sums {b i j : ℕ} (hb : 1 < b) (hj : j ≤ i + 1)
    {g A c : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hc : 0 < c) (gm : ℕ → ℝ)
    (hgm : ∀ k < j, c * couplingScale g k ≤ gm k) :
    let r := ((b : ℝ) ^ 2)⁻¹
    (∑ k ∈ range j, shootAllowance b g A i k) ≤ A * g * (1 - r)⁻¹ ∧
    (∑ k ∈ range j, shootAllowance b g A i k / gm k) ≤ (A / c) * (1 - r)⁻¹ := by
  intro r
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb' (by decide : (2 : ℕ) ≠ 0))
  have hs := shooting_backward_geom_sum hr hr₁ hj
  have hg' (k : ℕ) : couplingScale g k ≤ g := by
    exact (shooting_couplingScale_antitone hg (Nat.zero_le k)).trans_eq (shooting_couplingScale_zero g)
  constructor
  · refine (sum_le_sum (g := fun k => A * g * r ^ (i - k)) fun k hk => ?_).trans ?_
    · rw [shooting_allowance_geom hb (by have := mem_range.mp hk; omega)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg' i) hA) (pow_nonneg hr.le _)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (mul_nonneg hA hg.le)
  · refine (sum_le_sum (g := fun k => (A / c) * r ^ (i - k)) fun k hk => ?_).trans ?_
    · have hk' : k ≤ i := by have := mem_range.mp hk; omega
      have hck : 0 < c * couplingScale g k := mul_pos hc (shooting_couplingScale_pos hg k)
      have hgk : 0 < gm k := hck.trans_le (hgm k (mem_range.mp hk))
      rw [shooting_allowance_geom hb hk', div_le_iff₀ hgk]
      have hA' : 0 ≤ A / c := div_nonneg hA hc.le
      calc
        _ ≤ A * couplingScale g k * r ^ (i - k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shooting_couplingScale_antitone hg hk') hA)
            (pow_nonneg hr.le _)
        _ = (A / c * r ^ (i - k)) * (c * couplingScale g k) := by field_simp [hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgm k (mem_range.mp hk)) (mul_nonneg hA' (pow_nonneg hr.le _))
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (div_nonneg hA hc.le)

end Phi44.Proofs
