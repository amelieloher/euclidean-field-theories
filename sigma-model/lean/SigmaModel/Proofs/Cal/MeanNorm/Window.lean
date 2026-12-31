module

public import SigmaModel.Proofs.Cal.MeanNorm.Estimates
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Defs.Obs.Grid
public import SigmaModel.Defs.Step.Prefix

/-!
# The torus of Section 9 is admitted by the tower of Paper 1, P2:L5097–5103
With logarithmically many levels of room above level `i`, the tower of Paper 1 stopped at a fixed
strength `Hp` admits the torus of side `L^i (m L^depth)` through level `i`, with the margin that
its spin means require.
-/

public section

open Real

namespace SigmaModel.CalMeanNorm

/-- The strength of the levels of a tower stopped at `Hp` is at most linear in the number of levels
above the comparison level. -/
theorem tower_scale_le {n L N i k : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) {β Hp b C₁ : ℝ}
    (hHp : 1 ≤ Hp) (hb : 1 ≤ b) (hki : k ≤ i) (hiN : i ≤ N)
    (hN : (N : ℝ) * log L ≤ logLength n β - logLength n Hp)
    (hclock : |logLength n b - logLength n β + i * log L| ≤ C₁)
    (hb₁ : Hp + ((n : ℝ) - 2) * C₁ / (2 * π) ≤ b)
    (hb₂ : ((n : ℝ) - 2) * log L / (2 * π) ≤ b) :
    Hp ≤ Hp + stiffGamma n L * ((N - k : ℕ) : ℝ) ∧
      Hp + stiffGamma n L * ((N - k : ℕ) : ℝ) ≤ (2 + b) * (2 + ((i - k : ℕ) : ℝ)) := by
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlogL : 0 ≤ log (L : ℝ) := log_nonneg (by exact_mod_cast hL)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans hclock
  set c₁ := ((n : ℝ) - 2) * C₁ / (2 * π) with hc₁def
  set c₂ := ((n : ℝ) - 2) * log L / (2 * π) with hc₂def
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hγ : stiffGamma n L = c₂ := rfl
  have hkN : k ≤ N := hki.trans hiN
  have hik : (k : ℝ) ≤ i := by exact_mod_cast hki
  refine ⟨le_add_of_nonneg_right (hγ ▸ mul_nonneg hc₂ (Nat.cast_nonneg _)), ?_⟩
  rw [hγ, Nat.cast_sub hkN, Nat.cast_sub hki]
  have h1 : logLength n β - k * log L ≤ logLength n b + C₁ + ((i : ℝ) - k) * log L := by
    have h := (abs_le.mp hclock).1
    linarith only [h]
  have h2 : ((N : ℝ) - k) * log L ≤ logLength n β - k * log L := by
    have h := logLength_nonneg hn hHp
    linarith only [h, hN]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hn2
  have h4 := le_two_pi_mul hn hb
  have h5 : c₂ * ((N : ℝ) - k) ≤ b + c₁ + c₂ * ((i : ℝ) - k) := by
    have h6 : c₂ * ((N : ℝ) - k) = ((n : ℝ) - 2) * (((N : ℝ) - k) * log L) / (2 * π) := by
      rw [hc₂def]; ring
    have h7 : b + c₁ + c₂ * ((i : ℝ) - k) =
        (2 * π * b + ((n : ℝ) - 2) * C₁ + ((n : ℝ) - 2) * (((i : ℝ) - k) * log L)) /
          (2 * π) := by
      rw [hc₁def, hc₂def]; field_simp
    rw [h6, h7]
    refine div_le_div_of_nonneg_right ?_ two_pi_pos.le
    linarith only [h3, h4]
  have h8 := mul_le_mul_of_nonneg_right hb₂ (show (0 : ℝ) ≤ (i : ℝ) - k by linarith only [hik])
  linarith only [h5, h8, hb₁, hik, hb, hc₁]

/-- Admission of the rectangular prefix and the margin at level `i`. -/
theorem window {n L N i depth m : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 4 ≤ L) (hm : 1 ≤ m)
    (φ : ℝ → ℝ) {β Hp P D A Pper b B C₁ : ℝ} (hHp : 1 ≤ Hp) (hA : 0 ≤ A) (hPper : 1 ≤ Pper)
    (hb : 1 ≤ b) (hbA : 32 * A ≤ b) (hB₀ : 0 ≤ B) (hBb : B ≤ 2 * b)
    (hdN : i + depth ≤ N)
    (hN : (N : ℝ) * log L ≤ logLength n β - logLength n Hp)
    (hclock : |logLength n b - logLength n β + i * log L| ≤ C₁)
    (hb₁ : Hp + ((n : ℝ) - 2) * C₁ / (2 * π) ≤ b)
    (hb₂ : ((n : ℝ) - 2) * log L / (2 * π) ≤ b)
    (hroom : (2 * Pper + 2) / log L * log (2 + b) ≤ depth)
    (t : ℕ) [NeZero t] (ht : t = m * L ^ depth) :
    (rectChain (towerSide L t i) (towerSide L t i)).IsAdmitted (fun _ => ordinaryGrid φ L)
        (⟨L, Hp, P, D, N⟩ : StepScales n) A i ∧
      LocMargin L N i (towerSide L t i 0) (towerSide L t i 0) B Pper := by
  have hiN : i ≤ N := (Nat.le_add_right _ _).trans hdN
  have hpow : (2 + b) ^ (2 * Pper + 2) ≤ (L : ℝ) ^ depth :=
    room_pow (by linarith only [hb]) (by omega) hroom
  have hsquare : (2 + b) ^ 2 ≤ (L : ℝ) ^ depth := by
    refine le_trans ?_ hpow
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith only [hb])
      (by push_cast; linarith only [hPper])
  have hdepth : 1 ≤ depth := by
    rcases Nat.eq_zero_or_pos depth with h | h
    · rw [h, pow_zero] at hsquare
      have h1 : (1 : ℝ) < (2 + b) ^ 2 := one_lt_pow₀ (by linarith only [hb]) two_ne_zero
      exact absurd (h1.trans_le hsquare) (lt_irrefl _)
    · exact h
  constructor
  · refine rectChain_isAdmitted φ L t t i _ A hiN fun k hk => ?_
    refine (and_self_iff).mpr ?_
    obtain ⟨hX1, hX⟩ := tower_scale_le (L := L) (N := N) hn (by omega) hHp hb hk hiN hN
      hclock hb₁ hb₂
    have h := long_side (A := A) (b := b) (m := m) (depth := depth) (d := i - k)
      hA hL hm hb hbA (hHp.trans hX1) hX hsquare
    have htR : (t : ℝ) = (m : ℝ) * (L : ℝ) ^ depth := by
      rw [ht, Nat.cast_mul, Nat.cast_pow]
    rw [htR]
    exact h
  · have hdvd : L ^ (i + depth) ∣ towerSide L t i 0 := by
      refine ⟨m, ?_⟩
      rw [towerSide, Nat.sub_zero, ht, pow_add]
      ring
    refine ⟨i + depth, by omega, hdN, hdvd, hdvd, ?_⟩
    rw [Nat.add_sub_cancel_left]
    have hB : B ≤ (2 + b) ^ 2 := by nlinarith only [hBb, hb]
    refine (rpow_le_rpow hB₀ hB (by linarith only [hPper])).trans (le_trans ?_ hpow)
    rw [← rpow_natCast_mul (by linarith only [hb])]
    exact rpow_le_rpow_of_exponent_le (by linarith only [hb]) (by push_cast; linarith only)

end SigmaModel.CalMeanNorm
