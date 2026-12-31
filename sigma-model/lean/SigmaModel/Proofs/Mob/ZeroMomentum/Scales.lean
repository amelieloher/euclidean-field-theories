module

public import SigmaModel.Proofs.Mob.WaveScales.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Comparison of grid stiffnesses at the two observation lengths, L5684. -/

public section

namespace SigmaModel.MobZeroMomentumBounds

open Real

private theorem grid_rounding {L : ℕ} (hL : 1 < (L : ℝ)) {r : ℝ} (hr : 1 ≤ r) :
    (L : ℝ) ^ ⌊logb L r⌋₊ ≤ r ∧ r < (L : ℝ) ^ (⌊logb L r⌋₊ + 1) := by
  have hf := Nat.floor_le (logb_nonneg hL hr)
  have hc := Nat.lt_floor_add_one (logb (L : ℝ) r)
  have hl := log_pos hL
  have hrp : 0 < r := by linarith
  constructor
  · apply (log_le_log_iff (by positivity) hrp).mp
    rw [log_pow]
    exact (le_div_iff₀ hl).mp hf
  · apply (log_lt_log_iff hrp (by positivity)).mp
    rw [log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hl).mp hc

private theorem grid_index_le {L N : ℕ} (hL : 1 < (L : ℝ)) {r : ℝ}
    (hr : 1 ≤ r) (hrN : r ≤ (L : ℝ) ^ N) : ⌊logb L r⌋₊ ≤ N := by
  have h := (grid_rounding hL hr).1.trans hrN
  exact (pow_le_pow_iff_right₀ hL).mp h

/-- Above a stiffness threshold, doubling the observation length stays in the grid.
The two grid stiffnesses differ by at most `(n-2) log (2L)`. -/
theorem doubled_stiffness {n L m : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m) :
    ∃ T : ℝ, 1 < T ∧ ∀ {β r B : ℝ}, H ≤ β → 1 ≤ r →
      r ≤ (L : ℝ) ^ gridTop n L H β →
      IsRemaining n β ((L : ℝ) ^ ⌊logb L r⌋₊) B → T ≤ B →
      ∀ R, IsFullWeakPeriod n L m H β R →
      2 * r ≤ (L : ℝ) ^ gridTop n L H β ∧
      ∃ B', IsRemaining n β ((L : ℝ) ^ ⌊logb L (2 * r)⌋₊) B' ∧
        1 ≤ B' ∧ B' ≤ B ∧ B - B' ≤ ((n : ℝ) - 2) * log (2 * L) := by
  classical
  obtain ⟨C, T, _, hT, hs⟩ := MobWaveScales.proof n L hn hL H hH m hm
    1 (by norm_num) (2 * log L + 1) (by linarith) 1 (by norm_num)
  refine ⟨T, hT, ?_⟩
  intro β r B hβ hr hrN hB hTB R hfull
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hbase : (2 * π)⁻¹ ≤ H := by
    exact (inv_le_one_of_one_le₀ (by linarith [pi_gt_three])).trans (by linarith)
  let N := gridTop n L H β
  have hex : ∀ q : ℕ, ∃ b, q ≤ N → IsRemaining n β ((L : ℝ) ^ q) b ∧ H ≤ b := by
    intro q
    by_cases hq : q ≤ N
    · obtain ⟨b, hb⟩ := GridRemaining.proof n hn L hL H β hbase hβ q hq
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose b hb using hex
  have hrem : ∀ q ≤ N, IsRemaining n β ((L : ℝ) ^ q) (b q) := fun q hq =>
    (hb q hq).1
  have hj := grid_index_le hL' hr hrN
  have heq := isRemaining_unique hn hB (hrem _ hj)
  obtain ⟨Br, _, _, _, _, _, _, hdouble, _⟩ :=
    hs β r b hβ hr hrN hrem (heq ▸ hTB) R hfull
  have hr₂ : 1 ≤ 2 * r := by linarith
  have hj₂ := grid_index_le hL' hr₂ hdouble
  let j := ⌊logb L r⌋₊
  let j' := ⌊logb L (2 * r)⌋₊
  have hjj : j ≤ j' := by
    apply Nat.floor_mono
    unfold logb
    exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith))
      (log_pos hL').le
  have hpow : (L : ℝ) ^ j ≤ (L : ℝ) ^ j' := pow_le_pow_right₀ hL'.le hjj
  have hb' := (hb j' hj₂).1
  have hb'1 : 1 ≤ b j' := by linarith [(hb j' hj₂).2]
  have hchange := LocPressureNodes.remaining_change hn hb' hB hb'1 hpow
  refine ⟨hdouble, b j', hb', hb'1, hchange.1, hchange.2.trans ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply log_le_log (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (L : ℝ) ^ j)).mpr
  have hlo := (grid_rounding hL' hr₂).1
  have hhi := (grid_rounding hL' hr).2
  rw [pow_succ] at hhi
  change (L : ℝ) ^ j' ≤ 2 * r at hlo
  change r < (L : ℝ) ^ j * L at hhi
  linarith only [hlo, hhi]

/-- The smaller stiffness has comparable error scale, and the ratio of the
response normalizations is close to one. -/
theorem compare_scales {n : ℕ} (hn : 3 ≤ n) {β B b K : ℝ}
    (hβ : 0 < β) (hB : 1 ≤ B) (hb : 1 ≤ b) (hbb : b ≤ B)
    (hK : 0 ≤ K) (hgap : B - b ≤ K) (hhalf : 2 * K ≤ B) :
    mobEpsilon b ≤ 2 * mobEpsilon B ∧
      1 - K * mobEpsilon B ≤ mobilityScale n β b / mobilityScale n β B ∧
      mobilityScale n β b / mobilityScale n β B ≤ 1 := by
  have hBp : 0 < B := by linarith
  have hbp : 0 < b := by linarith
  have hhalf' : B / 2 ≤ b := by linarith
  have hε : mobEpsilon b ≤ 2 * mobEpsilon B := by
    unfold mobEpsilon
    calc
      _ ≤ (B / 2) ^ (-(1 / 3 : ℝ)) :=
        rpow_le_rpow_of_nonpos (by positivity) hhalf' (by norm_num)
      _ = B ^ (-(1 / 3 : ℝ)) / (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
        div_rpow hBp.le (by norm_num) _
      _ ≤ 2 * B ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_inv, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
          (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 2)⁻¹ := inv_nonneg.mpr (by linarith)
  have hκ' : ((n : ℝ) - 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hratio : mobilityScale n β b / mobilityScale n β B =
      (b / B) ^ (((n : ℝ) - 2)⁻¹) := by
    unfold mobilityScale
    rw [← div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hratio]
  have hx : b / B ≤ 1 := (div_le_one hBp).2 hbb
  have hxl : b / B ≤ (b / B) ^ (((n : ℝ) - 2)⁻¹) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_ge (by positivity : 0 < b / B) hx hκ'
  have hε' : B⁻¹ ≤ mobEpsilon B := by
    unfold mobEpsilon
    simpa only [rpow_neg_one] using
      rpow_le_rpow_of_exponent_le hB (by norm_num : (-1 : ℝ) ≤ -(1 / 3 : ℝ))
  refine ⟨hε, ?_, rpow_le_one (by positivity) hx hκ⟩
  apply le_trans _ hxl
  have hg : (B - b) / B ≤ K / B := div_le_div_of_nonneg_right hgap hBp.le
  rw [sub_div, div_self hBp.ne', div_eq_mul_inv K B] at hg
  linarith only [hg, mul_le_mul_of_nonneg_left hε' hK]

end SigmaModel.MobZeroMomentumBounds
