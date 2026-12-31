module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Scale bounds for MassAngleTrial, L6361–L6373. -/

public section

namespace SigmaModel.MassTrial

open Real

/-- A large remaining stiffness ensures a prescribed multiple of the cell fits
in every admitted period. -/
theorem fit {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (h : ℕ) : ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ {β b : ℝ} {j R : ℕ}, IsRemaining n β ((L : ℝ)^j) b →
      B₀ ≤ b → a * rBeta n β ≤ R → 16 * (L ^ h * L ^ j + 2) ≤ R := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let B₀ := max 1 ((n : ℝ) * (48 * (L : ℝ)^h / a))
  refine ⟨B₀, le_max_left _ _, ?_⟩
  intro β b j R hb hlarge hR
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hlarge
  have hb0 : 0 < b := by linarith
  have hl : b / (n - 2 : ℝ) ≤ logLength n b := by
    rw [logLength, div_le_div_iff_of_pos_right (by linarith : 0 < (n : ℝ) - 2)]
    nlinarith [Real.log_le_sub_one_of_pos hb0, Real.pi_gt_three]
  have hbig : 48 * (L : ℝ)^h / a ≤ logLength n b := by
    apply le_trans _ hl
    rw [le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
    have hB := (le_max_right 1 ((n : ℝ) * (48 * (L : ℝ)^h / a))).trans hlarge
    have hpos : 0 ≤ 48 * (L : ℝ)^h / a := by positivity
    dsimp [B₀] at hlarge
    nlinarith
  have hE : 48 * (L : ℝ)^h ≤ a * exp (logLength n b) := by
    have hh := hbig.trans (show logLength n b ≤ exp (logLength n b) by
      linarith [Real.add_one_le_exp (logLength n b)])
    simpa [mul_comm] using (div_le_iff₀ ha).mp hh
  have hrel : rBeta n β = exp (logLength n b) * (L : ℝ)^j := by
    rw [rBeta, show logLength n β = logLength n b + log ((L : ℝ)^j) by linarith [hb.2.2.2],
      exp_add, exp_log (by positivity)]
  rw [hrel, ← mul_assoc] at hR
  have hℓ : 1 ≤ (L : ℝ)^j := one_le_pow₀ hL'
  have hh : 1 ≤ (L : ℝ)^h := one_le_pow₀ hL'
  have hcast : 16 * ((L : ℝ)^h * (L : ℝ)^j + 2) ≤ (R : ℝ) := by
    have hbound := (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ (L : ℝ)^j)).trans hR
    have hm : 1 ≤ (L : ℝ)^h * (L : ℝ)^j := one_le_mul_of_one_le_of_one_le hh hℓ
    nlinarith
  exact_mod_cast hcast

/-- The short exponent is comparable to the long exponent and leaves the
required separation, including the factor √h at L6373. -/
theorem short_exponent {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
      let k := ⌊δ * h⌋₊
      1 ≤ k ∧ 64 ≤ L ^ k ∧ 2 * k ≤ h ∧
      δ * h / 2 ≤ (k : ℝ) ∧ (1 + (k : ℝ)) ≤ 2 * δ * h ∧
      (L : ℝ)^k * Real.sqrt h ≤ (L : ℝ)^h := by
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt (8 / δ)
  have h0 : 1 ≤ h₀ := by
    by_contra! ht
    have : h₀ = 0 := by omega
    rw [this, Nat.cast_zero] at hh₀
    linarith [div_pos (by norm_num : (0 : ℝ) < 8) hδ]
  refine ⟨h₀, h0, fun h hh => ?_⟩
  dsimp only
  let k := ⌊δ * h⌋₊
  have hhreal : (h₀ : ℝ) ≤ h := by exact_mod_cast hh
  have h8 : 8 ≤ δ * h := by
    have := (div_lt_iff₀ hδ).mp hh₀
    nlinarith
  have hk1 : (k : ℝ) ≤ δ * h := Nat.floor_le (by positivity)
  have hk2 : δ * h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk6 : 6 ≤ k := by
    have : (6 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkhalf : 2 * k ≤ h := by
    have : 2 * (k : ℝ) ≤ h := by nlinarith
    exact_mod_cast this
  have hLpos : 0 < (L : ℝ) := by positivity
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow (m : ℕ) : (m : ℝ) + 1 ≤ (L : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul ih hL2 (by norm_num) (by positivity : 0 ≤ (L : ℝ)^m)
      linarith
  have hdiff : (h : ℝ) ≤ 2 * ((h - k : ℕ) : ℝ) := by
    have : h ≤ 2 * (h - k) := by omega
    exact_mod_cast this
  have hsqrt : Real.sqrt h ≤ (L : ℝ)^(h-k) := by
    have hm := hpow (h-k)
    have hm0 : 0 ≤ ((h-k : ℕ) : ℝ) := by positivity
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) h)
    nlinarith [Real.sqrt_nonneg (h : ℝ), sq_nonneg (((h-k : ℕ) : ℝ))]
  refine ⟨by omega, ?_, hkhalf, by linarith, by linarith, ?_⟩
  · exact (show 64 ≤ L^6 by
      calc 64 = 2^6 := by norm_num
           _ ≤ L^6 := Nat.pow_le_pow_left hL _).trans (Nat.pow_le_pow_right (by omega) hk6)
  · calc
      _ ≤ (L : ℝ)^k * (L : ℝ)^(h-k) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (L : ℝ)^h := by rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ h)]

end SigmaModel.MassTrial
