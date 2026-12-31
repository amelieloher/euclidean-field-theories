module

public import SigmaModel.Statements.Point.Tests
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Model.Literal.GridRemaining

/-! RangeTestScale, L7355 and L7370–L7383: choose a grid length below the
resolvent length with a fixed reserve at the end of the grid. -/

public section

open Real Filter

namespace SigmaModel

namespace RangeTestScale

private theorem round_length {L : ℕ} (hL : 1 < (L : ℝ)) {r : ℝ} (hr : 1 ≤ r) :
    ∃ j : ℕ, r / L < (L : ℝ) ^ j ∧ (L : ℝ) ^ j ≤ r := by
  let j := ⌊Real.logb L r⌋₊
  have hl : 0 < Real.log L := Real.log_pos hL
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hj := (le_div_iff₀ hl).mp (Nat.floor_le (Real.logb_nonneg hL hr))
  have hj' := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (Real.logb L r))
  change (j : ℝ) * Real.log L ≤ Real.log r at hj
  change Real.log r < ((j : ℝ) + 1) * Real.log L at hj'
  refine ⟨j, ?_, ?_⟩
  · apply (div_lt_iff₀ (zero_lt_one.trans hL)).2
    rw [← pow_succ]
    apply (Real.log_lt_log_iff hr₀ (by positivity)).1
    rw [Real.log_pow, Nat.cast_succ]
    exact hj'
  · apply (Real.log_le_log_iff (by positivity) hr₀).1
    rwa [Real.log_pow]

private theorem xi_bounds {r β z ε : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hr : 2 / ε ≤ r) (hz : 0 ≤ z) (hz' : z ≤ β / (2 / ε) ^ 2) :
    let ξ := (r ^ (-2 : ℤ) + z / β).sqrt⁻¹
    0 < ξ ∧ 1 ≤ ε * ξ ∧ ξ ≤ r := by
  dsimp only
  have hr₀ : 0 < r := (div_pos (by norm_num) hε).trans_le hr
  rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat]
  have hri : r⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ hr₀ (by positivity : 0 < ε / 2)]
    convert hr using 1
    field_simp
  have hri' : (r ^ 2)⁻¹ ≤ (ε / 2) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hri 2
  have hz'' : z / β ≤ (ε / 2) ^ 2 := by
    apply (div_le_iff₀ hβ).2
    refine hz'.trans_eq ?_
    field_simp
  let s := (r ^ 2)⁻¹ + z / β
  have hs : 0 < s := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hz hβ.le)
  have hroot := Real.sqrt_pos.2 hs
  have hupper : Real.sqrt s ≤ ε := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hε.le, by dsimp [s]; nlinarith⟩
  have hlower : r⁻¹ ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ r⁻¹)]
    apply Real.sqrt_le_sqrt
    rw [inv_pow]
    exact le_add_of_nonneg_right (div_nonneg hz hβ.le)
  refine ⟨inv_pos.mpr hroot, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hroot, one_mul]
    exact hupper
  · rw [inv_le_comm₀ hroot hr₀]
    exact hlower

private theorem grid_reserve {L j h N : ℕ} (hL : 1 < (L : ℝ))
    {r ε c : ℝ} (hr : 0 ≤ r) (hj : (L : ℝ) ^ j ≤ ε * r)
    (hε : ε ≤ c / (L : ℝ) ^ (h + 2)) (hN : c * r ≤ (L : ℝ) ^ N) :
    j + h + 2 ≤ N := by
  have hp : 0 < (L : ℝ) ^ (h + 2) := by positivity
  apply (pow_le_pow_iff_right₀ hL).1
  rw [add_assoc, pow_add]
  calc
    _ ≤ (ε * r) * (L : ℝ) ^ (h + 2) :=
      mul_le_mul_of_nonneg_right hj hp.le
    _ = (ε * (L : ℝ) ^ (h + 2)) * r := by ring
    _ ≤ c * r := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).1 hε) hr
    _ ≤ _ := hN

private theorem stiffness_lower {n : ℕ} (hn : 3 ≤ n) {β r B Bstar : ℝ}
    (hB : IsRemaining n β r B) (hstar : (2 * Real.pi)⁻¹ ≤ Bstar)
    (hr : r ≤ Real.exp (-logLength n Bstar) * rBeta n β) : Bstar ≤ B := by
  have hrpos : 0 < r := zero_lt_one.trans_le hB.1
  have hlog := Real.log_le_log hrpos hr
  change Real.log r ≤ Real.log (Real.exp (-logLength n Bstar) *
    Real.exp (logLength n β)) at hlog
  rw [← Real.exp_add, Real.log_exp] at hlog
  apply ((logLength_strictMonoOn hn).le_iff_le hstar hB.2.2.1).1
  rw [hB.2.2.2]
  linarith

theorem proof : RangeTestScale.Stmt := by
  intro n L hn hL H a Bstar hH ha hstar h _
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hbase : (2 * Real.pi)⁻¹ ≤ H :=
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans (by linarith)
  obtain ⟨c, C, hc, _, hg⟩ := grid_compare hn hL H
  let ε := min (Real.exp (-logLength n Bstar))
    (min (c / (L : ℝ) ^ (h + 2)) (min (1 / (L : ℝ) ^ h) (a / (40 * (L : ℝ) ^ h))))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have heB : ε ≤ Real.exp (-logLength n Bstar) := min_le_left _ _
  have heN : ε ≤ c / (L : ℝ) ^ (h + 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have heh : ε ≤ 1 / (L : ℝ) ^ h :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hea : ε ≤ a / (40 * (L : ℝ) ^ h) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he1 : ε ≤ 1 := heh.trans (div_le_self zero_le_one (one_le_pow₀ hL'.le))
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hg.and ((tendsto_rBeta hn).eventually_ge_atTop (2 / ε)))
  refine ⟨2 / ε, ε, max H T, ?_, hε, le_max_left _ _, ?_⟩
  · apply (le_div_iff₀ hε).2
    linarith
  intro β z hβ hz hz'
  have hβH : H ≤ β := (le_max_left _ _).trans hβ
  have hβpos : 0 < β := by linarith
  obtain ⟨hgrid, hr⟩ := hT β ((le_max_right _ _).trans hβ)
  let ξ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹
  obtain ⟨hξ, hξ₁, hξr⟩ := xi_bounds hε hβpos hr hz hz'
  obtain ⟨j, hjlo, hjhi⟩ := round_length hL' hξ₁
  have hrpos : 0 < rBeta n β := Real.exp_pos _
  have hjr := hjhi.trans (mul_le_mul_of_nonneg_left hξr hε.le)
  have hjN := grid_reserve hL' hrpos.le hjr heN (by exact_mod_cast hgrid.1)
  obtain ⟨B, hB, _⟩ := GridRemaining.proof n hn L hL H β hbase hβH j (by omega)
  have hBstar := stiffness_lower hn hB (hbase.trans hstar)
    (hjr.trans (mul_le_mul_of_nonneg_right heB hrpos.le))
  have hℓξ : (L : ℝ) ^ (j + h) ≤ ξ := by
    rw [pow_add]
    calc
      _ ≤ (ε * ξ) * (L : ℝ) ^ h := mul_le_mul_of_nonneg_right hjhi (by positivity)
      _ = (ε * (L : ℝ) ^ h) * ξ := by ring
      _ ≤ 1 * ξ := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (by positivity : 0 < (L : ℝ) ^ h)).1 heh) hξ.le
      _ = _ := one_mul _
  refine ⟨j, B, hjN, hB, hBstar, hjlo, hjhi, ?_, ?_⟩
  · change β / ξ ^ 2 ≤ _
    rw [mul_comm 2 _, pow_mul]
    exact div_le_div_of_nonneg_left hβpos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hℓξ 2)
  · rw [pow_add]
    calc
      _ ≤ 40 * ((ε * rBeta n β) * (L : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjr (by positivity))
          (by norm_num)
      _ = (ε * (40 * (L : ℝ) ^ h)) * rBeta n β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (by positivity : 0 < 40 * (L : ℝ) ^ h)).1 hea) hrpos.le

end RangeTestScale
end SigmaModel
