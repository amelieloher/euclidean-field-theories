module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scales for `SpinAuxPotentialBound.Stmt`
L3291–L3295 and L3322–L3326. The rescaled clip stays in a fixed graph chart
and the kinetic tail is at most the squared noise.
-/

public section

open Filter

namespace SigmaModel.SpinAuxPotential

theorem noise_sq {b : ℝ} (hb : 0 ≤ b) : spinNoise b ^ 2 = b⁻¹ := by
  rw [spinNoise, inv_pow, Real.sq_sqrt hb]

theorem small_chart (c : ℝ) (hc : 0 < c) : ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      1 ≤ σ ∧ 2 * spinNoise b * σ ^ 20 ≤ 1 / 64 ∧
      Real.exp (-c * σ ^ 5) ≤ spinNoise b ^ 2 := by
  have he := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 20 (by norm_num)).def
    (show 0 < (1 / (128 * 4 ^ 20) : ℝ) by positivity)
  have h : ∀ᶠ b : ℝ in atTop, 1 < b ∧ ∀ σ : ℝ, 1 + Real.log b / 2 ≤ σ →
      σ ≤ 2 * (1 + Real.log b) → 1 ≤ σ ∧
      2 * spinNoise b * σ ^ 20 ≤ 1 / 64 ∧
      Real.exp (-c * σ ^ 5) ≤ spinNoise b ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), he,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (4 / c)] with b hb he hl hc'
    refine ⟨hb, fun σ h₁ h₂ => ?_⟩
    have hb' : 0 < b := zero_lt_one.trans hb
    have hσ : 1 ≤ σ := by linarith
    have hp : σ ^ 20 ≤ 4 ^ 20 * Real.log b ^ 20 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (zero_le_one.trans hσ) (by linarith) 20
    have he' : Real.log b ^ 20 ≤ 1 / (128 * 4 ^ 20) * Real.sqrt b := by
      simpa only [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log b) 20,
        Nat.cast_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log b) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hb'.le _)] using he
    have hscale : σ ^ 20 ≤ Real.sqrt b / 128 := by
      refine hp.trans ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_)
      ring
    refine ⟨hσ, ?_, ?_⟩
    · rw [spinNoise]
      calc
        2 * (Real.sqrt b)⁻¹ * σ ^ 20 ≤ 2 * (Real.sqrt b)⁻¹ * (Real.sqrt b / 128) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = 1 / 64 := by
          field_simp [(Real.sqrt_pos.mpr hb').ne']
          norm_num
    · rw [noise_sq hb'.le, ← Real.exp_log hb', ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hcσ : 2 ≤ c * σ := by
        have hd := (div_le_iff₀ hc).mp hc'
        nlinarith [mul_le_mul_of_nonneg_left h₁ hc.le]
      have hσ5 : σ ^ 2 ≤ σ ^ 5 := pow_le_pow_right₀ hσ (by decide)
      have h' := mul_le_mul_of_nonneg_right hcσ (zero_le_one.trans hσ)
      nlinarith only [mul_le_mul_of_nonneg_left hσ5 hc.le, h', h₁]
  obtain ⟨b₀, h₀⟩ := eventually_atTop.mp h
  exact ⟨b₀, (h₀ _ le_rfl).1, fun b σ hb => (h₀ b hb).2 σ⟩

/-- A uniform cardinality bound for both auxiliary tori. -/
theorem site_card_bound (a : ℝ) (L : ℕ) [NeZero L] (ha : 1 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b σ : ℝ, 1 ≤ b → 1 ≤ σ → Real.log b ≤ 2 * σ →
      let X := spinAux L (spinRadius a b)
      (Fintype.card (X.Grp 0) : ℝ) ≤ C * σ ^ 20 ∧
      (Fintype.card (X.Grp 1) : ℝ) ≤ C * σ ^ 20 := by
  let A := a * (2 ^ 10 + 1) + 1
  let B := 8 * A + 3
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hA : 1 ≤ A := le_add_of_nonneg_left (by
    have ha' : 0 ≤ a := zero_le_one.trans ha
    positivity)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨((L : ℝ) * B) ^ 2, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hB), ?_⟩
  intro b σ hb hσ hlog X
  let r := spinRadius a b
  let k := ⌈4 * (r : ℝ) / L⌉₊
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ
  have hσ₁ : 1 ≤ σ ^ 10 := one_le_pow₀ hσ
  have hpow : Real.log b ^ 10 ≤ 2 ^ 10 * σ ^ 10 :=
    (pow_le_pow_left₀ (Real.log_nonneg hb) hlog 10).trans_eq (mul_pow _ _ _)
  have hceil := (Nat.ceil_lt_add_one (pow_nonneg (Real.log_nonneg hb) 10)).le
  have hN : (⌈Real.log b ^ 10⌉₊ : ℝ) ≤ (2 ^ 10 + 1) * σ ^ 10 := by linarith
  have hr : (r : ℝ) ≤ A * σ ^ 10 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (⌈Real.log b ^ 10⌉₊ : ℝ))).le.trans ?_
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hN (zero_le_one.trans ha), hσ₁]
  have hk : (k : ℝ) ≤ 4 * (r : ℝ) + 1 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (r : ℝ) / L)).le.trans ?_
    gcongr
    exact div_le_self (by positivity) hL
  have hs : (spinAuxSide L r : ℝ) ≤ B * σ ^ 10 := by
    change ((2 * k).succ : ℝ) ≤ B * σ ^ 10
    push_cast
    dsimp [B]
    nlinarith only [hk, hr, hσ₁]
  have hcard₀ : (Fintype.card (X.Grp 0) : ℝ) = ((L : ℝ) * spinAuxSide L r) ^ 2 := by
    change (Fintype.card (Site (towerSide L (spinAuxSide L r) 1 0)
      (towerSide L (spinAuxSide L r) 1 0)) : ℝ) = _
    simp [Site, Fintype.card_prod, ZMod.card, towerSide, pow_two]
  have hcard₁ : (Fintype.card (X.Grp 1) : ℝ) = (spinAuxSide L r : ℝ) ^ 2 := by
    change (Fintype.card (Site (towerSide L (spinAuxSide L r) 1 1)
      (towerSide L (spinAuxSide L r) 1 1)) : ℝ) = _
    simp [Site, Fintype.card_prod, ZMod.card, towerSide, pow_two]
  have hmain := pow_le_pow_left₀ (by positivity : 0 ≤ (L : ℝ) * spinAuxSide L r)
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L)) 2
  rw [show ((L : ℝ) * (B * σ ^ 10)) ^ 2 = (L * B) ^ 2 * σ ^ 20 by ring] at hmain
  refine ⟨hcard₀.trans_le hmain, hcard₁.trans_le ?_⟩
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (spinAuxSide L r))) 2).trans hmain

/-- The number of spins read by one smooth action remainder. -/
theorem patch_card_bound {σ : ℝ} (hσ : 1 ≤ σ) :
    (Fintype.card (spinActionPatch σ 0) : ℝ) ≤ 25 * σ ^ 12 := by
  let r := ⌈σ ^ 6⌉₊
  have hr : (r : ℝ) ≤ 2 * σ ^ 6 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ σ ^ 6)).le.trans
      (by linarith [one_le_pow₀ hσ (n := 6)])
  have hcard : Fintype.card (spinActionPatch σ 0) = (2 * r + 1) ^ 2 := by
    rw [Fintype.card_coe, spinActionPatch, spinWindow, Fintype.card_piFinset]
    have he (i : Fin 2) : (Finset.Icc ((0 : Lattice) i - (r : ℤ)) ((0 : Lattice) i + r)).card =
        2 * r + 1 := by
      rw [Int.card_Icc]
      simp only [Pi.zero_apply, zero_sub, zero_add]
      omega
    change (∏ i : Fin 2, (Finset.Icc ((0 : Lattice) i - (r : ℤ)) ((0 : Lattice) i + r)).card) = _
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  push_cast
  have h : 2 * (r : ℝ) + 1 ≤ 5 * σ ^ 6 := by linarith [one_le_pow₀ hσ (n := 6)]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by ring)

/-- The quadratic scaling and the common fourth-order factor. -/
theorem chart_powers {b S : ℝ} (hb : 0 < b) :
    b * (spinNoise b * S) ^ 2 = S ^ 2 ∧
      b * (spinNoise b * S) ^ 4 = spinNoise b ^ 2 * S ^ 4 := by
  have h : b * spinNoise b ^ 2 = 1 := by rw [noise_sq hb.le, mul_inv_cancel₀ hb.ne']
  constructor
  · rw [mul_pow, ← mul_assoc, h, one_mul]
  · rw [show b * (spinNoise b * S) ^ 4 =
      (b * spinNoise b ^ 2) * (spinNoise b ^ 2 * S ^ 4) by ring, h, one_mul]

end SigmaModel.SpinAuxPotential
