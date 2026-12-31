module

public import SigmaModel.Statements.Spin.Action
public import SigmaModel.Proofs.Spin.Smoothing.Geometry
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Loc.Far.Scales

/-!
# Logarithmic patch and strength estimates for SpinActionSmoothing

The active window grows polynomially in the logarithmic cutoff (L3269 and
L3282). The common rate for the six scaled jets is set before the accuracy.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinSmoothing

theorem spinNoise_pow_six {b : ℝ} (hb : 0 ≤ b) : spinNoise b ^ 6 = (b ^ 3)⁻¹ := by
  rw [spinNoise, inv_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hb]

theorem square_card_bound {σ : ℝ} (hσ : 1 ≤ σ) :
    (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1) ^ 2 ≤ 81 * σ ^ 12 := by
  have hs : 0 ≤ σ ^ 6 := by positivity
  have hl := (Nat.ceil_lt_add_one hs).le
  have hu : (1 : ℝ) ≤ σ ^ 6 := one_le_pow₀ hσ
  calc
    _ ≤ (9 * σ ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

theorem strength_patch_large (P D : ℝ) (hP : 1000 ≤ P) :
    ∃ b₀ C : ℝ, 2 ≤ b₀ ∧ 0 < C ∧
      ∀ {n : ℕ} (s : StepScales n) (i : ℕ) (b σ : ℝ),
        s.P = P → s.D = D → b₀ ≤ b → s.InRange i b →
        1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
        3 ≤ σ ∧ (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1) ^ 2 ≤ b ∧
          0 < spinNoise b ∧ spinNoise b ≤ s.u i ∧ s.u i ≤ 1 ∧
          0 ≤ s.δ i ∧ s.δ i ≤ C * spinNoise b ^ 6 * σ ^ ⌈max D 0⌉₊ := by
  let d := ⌈max D 0⌉₊
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le P (a := 1 / 2) (ε := 1) (by norm_num) (by norm_num))
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 12 (a := 1) (ε := (81 * 4 ^ 12)⁻¹)
      (by norm_num) (by positivity))
  let b₀ := max (Real.exp 4) (max (2 * T) R)
  have h₂ : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  refine ⟨b₀, 8 * (4 : ℝ) ^ d, h₂.trans (le_max_left _ _), by positivity, ?_⟩
  intro n s i b σ hsP hsD hb hr hσ₁ hσ₂
  let h := s.h i
  have hbie := (le_max_left _ _).trans hb
  have hb₀ : 0 < b := (Real.exp_pos _).trans_le hbie
  have hh₀ : 0 < h := by
    have hr' : b ≤ 2 * h := hr.2
    linarith
  have hlogb : 4 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hbie
  have hσ : 3 ≤ σ := by linarith
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hbexp : Real.exp 2 ≤ b := (Real.exp_le_exp.mpr (by norm_num)).trans hbie
  have hlow : b / 2 ≤ h := by linarith [hr.2]
  have hhigh : h ≤ 2 * b := by linarith [hr.1]
  obtain ⟨_, hlogh, _, hloghi⟩ := LocScore.scaleLogs hbexp hlow hhigh
  have hU : s.u i = Real.log h ^ P / Real.sqrt h := by
    rw [StepScales.u, stepU, stepP, hsP]
    rfl
  have hδ : s.δ i = Real.log h ^ D / h ^ 3 := by rw [StepScales.δ, stepDelta, hsD]; rfl
  have hbT : 2 * T ≤ b := (le_max_left (2 * T) R).trans
    ((le_max_right (Real.exp 4) (max (2 * T) R)).trans hb)
  have hboundh : T ≤ h := by linarith
  have hboundb : R ≤ b := (le_max_right (2 * T) R).trans
    ((le_max_right (Real.exp 4) (max (2 * T) R)).trans hb)
  refine ⟨hσ, ?_, hg, ?_, ?_, ?_, ?_⟩
  · refine (square_card_bound (by linarith)).trans ?_
    have he : σ ≤ 4 * Real.log b := by linarith
    have hpow := pow_le_pow_left₀ (show 0 ≤ σ by linarith) he 12
    have h' : Real.log b ^ (12 : ℕ) ≤ (81 * (4 : ℝ) ^ 12)⁻¹ * b := by
      simpa only [Real.rpow_one, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using hR b hboundb
    rw [mul_pow] at hpow
    nlinarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 81 by norm_num)]
  · exact (LocFar.scaleComparisons s (hsP ▸ hP) hbie hr).2.2.1
  · rw [hU, div_le_one (Real.sqrt_pos.mpr hh₀)]
    simpa only [Real.sqrt_eq_rpow, one_mul] using hT h hboundh
  · rw [hδ]
    positivity
  · rw [hδ, spinNoise_pow_six hb₀.le]
    have hD : D ≤ (d : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hp : Real.log h ^ D ≤ (4 * σ) ^ d := by
      calc
        _ ≤ Real.log h ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogh hD
        _ ≤ _ := by rw [Real.rpow_natCast]; gcongr; linarith
    have hi : h⁻¹ ≤ 2 * b⁻¹ := by
      rw [← div_eq_mul_inv, ← inv_div]
      exact inv_anti₀ (half_pos hb₀) hlow
    calc
      _ ≤ (4 * σ) ^ d * (2 * b⁻¹) ^ 3 := by
        rw [div_eq_mul_inv, ← inv_pow]
        gcongr
      _ = _ := by rw [mul_pow, mul_pow, inv_pow]; ring

theorem margin_patch_sides {L N i : ℕ} (hL : 3 ≤ L) {P B b : ℝ}
    (hP : 2 ≤ P) (hB : 2 ≤ B) (hb : b ≤ B ^ 2)
    {t w : ℕ → ℕ} [∀ k, NeZero (t k)] [∀ k, NeZero (w k)]
    (hside : ∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1))
    (hm : LocMargin L N i (t 0) (w 0) B P) :
    b ≤ (t i : ℝ) ∧ b ≤ (w i : ℝ) := by
  obtain ⟨j, hij, _, ht, hw, hmargin⟩ := hm
  have hle : b ≤ (L : ℝ) ^ (j - i) := by
    refine hb.trans ((?_: B ^ (2 : ℕ) ≤ B ^ P).trans hmargin)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hP)
  have key (u : ℕ → ℕ) [∀ k, NeZero (u k)] (hu : L ^ j ∣ u 0)
      (hs : ∀ k < i, u k = L * u (k + 1)) : b ≤ (u i : ℝ) := by
    have h₀ : u 0 = L ^ i * u i := by
      simpa only [towerSide, Nat.sub_zero] using
        (towerSide_of_chain L u i hs 0 (Nat.zero_le _)).symm
    have hdiv : L ^ (j - i) ∣ u i := by
      have he : L ^ j = L ^ i * L ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
      rw [h₀, he] at hu
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hu
    exact hle.trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hdiv)
  exact ⟨key t ht (fun k hk => (hside k hk).1), key w hw (fun k hk => (hside k hk).2)⟩

theorem rough_scaled_bound {σ u g δ C D A : ℝ} {d k : ℕ}
    (hσ : 1 ≤ σ) (hg : 0 ≤ g) (hu : 0 < u) (hgu : g ≤ u)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 1 ≤ D) (hk : k ≤ 6)
    (hd : δ ≤ A * g ^ 6 * σ ^ d) :
    g ^ k * (C * δ * ((1 + 4 * D * (spinActionPatch σ 0).card) / u) ^ k) ≤
      C * A * (1 + 100 * D) ^ 6 * g ^ 6 * σ ^ (d + 72) := by
  have hcard : ((spinActionPatch σ 0).card : ℝ) ≤ 25 * σ ^ 12 := by
    rw [spinActionPatch, window_card]
    push_cast
    have hs : 0 ≤ σ ^ 6 := by positivity
    have hl := (Nat.ceil_lt_add_one hs).le
    have hu' : (1 : ℝ) ≤ σ ^ 6 := one_le_pow₀ hσ
    refine (pow_le_pow_left₀ (by positivity) (show 2 * (⌈σ ^ 6⌉₊ : ℝ) + 1 ≤ 5 * σ ^ 6 by
      linarith) 2).trans_eq (by ring)
  have hA : (1 : ℝ) ≤ (1 + 100 * D) * σ ^ 12 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hσ)
  have hpoly : 1 + 4 * D * (spinActionPatch σ 0).card ≤ (1 + 100 * D) * σ ^ 12 := by
    have hu' : (1 : ℝ) ≤ σ ^ 12 := one_le_pow₀ hσ
    nlinarith [mul_le_mul_of_nonneg_left hcard (show 0 ≤ D by linarith)]
  have hratio : g / u ≤ 1 := (div_le_one hu).mpr hgu
  calc
    _ = C * δ * ((g / u) * (1 + 4 * D * (spinActionPatch σ 0).card)) ^ k := by
      rw [mul_pow, div_pow, div_pow]
      ring
    _ ≤ C * δ * ((1 + 100 * D) * σ ^ 12) ^ k := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      exact (mul_le_of_le_one_left (by positivity) hratio).trans hpoly
    _ ≤ C * δ * ((1 + 100 * D) * σ ^ 12) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hk) (by positivity)
    _ ≤ C * (A * g ^ 6 * σ ^ d) * ((1 + 100 * D) * σ ^ 12) ^ 6 := by
      gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

end SigmaModel.SpinSmoothing
