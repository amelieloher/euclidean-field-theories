module

public import SigmaModel.Statements.Screen.Decay

/-!
# Screening spacing threshold

`ScreenSpacingThreshold`, L6143 and L6181–L6185.
The angular tolerance is fixed before the probability constant, then the grid
spacing is increased to meet both the probability and the period constraints.
-/

public section

namespace SigmaModel

private theorem periodic_side {d k a r : ℕ} (h : d * k + 6 ≤ a) :
    2 ^ a * r = 2 ^ (a - d * k) * ((2 ^ d) ^ k * r) := by
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem spacing_geometry {L k : ℕ} (hL : 2 ≤ L) (hdy : IsDyadic L) (hk : 7 ≤ k) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧
      ∀ r : ℕ, 0 < r →
      4 * screenWidth r + 4 ≤ screenSpacing L k r ∧
      ∀ a b : ℕ, A₀ ≤ 2 ^ a → A₀ ≤ 2 ^ b →
        2 * screenWidth r ∣ 2 ^ a * r ∧ 2 * screenWidth r ∣ 2 ^ b * r ∧
        ∃ a' b', ScreeningTorus a' b' (screenSpacing L k r) (2 ^ a * r) (2 ^ b * r) := by
  obtain ⟨d, rfl⟩ := hdy
  refine ⟨2 ^ (d * k + 6), Nat.succ_le_of_lt (by positivity), ?_⟩
  intro r hr
  have hp : 128 ≤ (2 ^ d) ^ k := by
    calc
      128 = (2 : ℕ) ^ 7 := by decide
      _ ≤ 2 ^ k := pow_le_pow_right' (by decide) hk
      _ ≤ (2 ^ d) ^ k := Nat.pow_le_pow_left hL _
  constructor
  · unfold screenWidth screenSpacing
    have hm := Nat.mul_le_mul_right r hp
    omega
  intro a b ha hb
  have ha' : d * k + 6 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ha
  have hb' : d * k + 6 ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hb
  have hdiv (e : ℕ) (he : d * k + 6 ≤ e) : 2 * screenWidth r ∣ 2 ^ e * r := by
    have h : 5 ≤ e := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    subst e
    refine ⟨2 ^ j, ?_⟩
    simp only [screenWidth, pow_add]
    ring
  have hlarge (e : ℕ) (he : d * k + 6 ≤ e) : 40 ≤ 2 ^ (e - d * k) :=
    (by decide : 40 ≤ (2 : ℕ) ^ 6).trans (pow_le_pow_right' (by decide) (by omega))
  refine ⟨hdiv a ha', hdiv b hb', 2 ^ (a - d * k), 2 ^ (b - d * k), ?_⟩
  exact ⟨by unfold screenSpacing; positivity, hlarge a ha', hlarge b hb',
    periodic_side ha', periodic_side hb'⟩

theorem ScreenSpacingThreshold.proof : ScreenSpacingThreshold.Stmt := by
  intro L hL hdy
  let p : ℝ := (1 / 50) ^ (31 ^ 2 : ℕ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  refine ⟨p / 4, by positivity, ?_⟩
  intro D hD
  obtain ⟨j, hj⟩ := exists_nat_ge (D / (p / 2) / Real.log L)
  let k := max 7 j
  have hk : 7 ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  have hcast : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hm : D / (p / 2) ≤ (k : ℝ) * Real.log L :=
    (div_le_iff₀ hlog).mp (hj.trans hcast)
  have hden : 0 < 1 + (k : ℝ) * Real.log L := by positivity
  have hbound : D / (1 + (k : ℝ) * Real.log L) ≤ p / 2 := by
    apply (div_le_iff₀ hden).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < p / 2)).mp hm
    calc
      D ≤ (k : ℝ) * Real.log L * (p / 2) := hh
      _ = (p / 2) * ((k : ℝ) * Real.log L) := mul_comm _ _
      _ ≤ (p / 2) * (1 + (k : ℝ) * Real.log L) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  obtain ⟨A₀, hA₀, hgeom⟩ := spacing_geometry hL hdy hk
  refine ⟨k, A₀, hA₀, div_nonneg hD.le hden.le, ?_, hgeom⟩
  change 2 * (p / 4) + D / (1 + (k : ℝ) * Real.log L) ≤ p
  have hsum (P : ℝ) : 2 * (P / 4) + P / 2 = P := by ring
  exact (add_le_add (le_refl (2 * (p / 4))) hbound).trans (hsum p).le

end SigmaModel

