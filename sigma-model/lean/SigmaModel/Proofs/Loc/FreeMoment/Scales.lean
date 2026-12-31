module

public import SigmaModel.Statements.Loc.ChordScore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Stiffness thresholds and exceptional moments for `LocFreeMoment` (L3083–L3089). -/

public section

namespace SigmaModel.LocFreeMoment

open Filter
open scoped ENNReal

theorem smallLogPower (m : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, C * Real.log b ^ m ≤ ε * b := by
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := m)).bound
    (div_pos hε hC), eventually_ge_atTop (1 : ℝ)] with b hb hb₁
  have hb₀ : 0 ≤ b := by linarith
  have hl := Real.log_nonneg hb₁
  dsimp only [id] at hb
  rw [Real.norm_of_nonneg (pow_nonneg hl _), Real.norm_of_nonneg hb₀] at hb
  apply (le_div_iff₀' hC).mp
  rwa [mul_comm ε b, mul_div_assoc, mul_comm b]

private theorem exponentialError {b c : ℝ} (hc : 0 < c) {N p : ℕ}
    (hs : 1 ≤ Real.log b) (hB : 8 * (N : ℝ) / c ≤ Real.log b)
    (hb : 0 < b) (hp : (p : ℝ) ≤ 2 * Real.log b ^ (3 / 2 : ℝ)) :
    (b ^ N) ^ p * Real.exp (-c * Real.log b ^ 12) ^ (1 / 2 : ℝ) ≤
      Real.exp (-(c / 4) * Real.log b ^ 8) := by
  set s := Real.log b with he
  have h₁ : (p : ℝ) ≤ 2 * s ^ 2 := hp.trans (by
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
  have h₂ : 8 * (N : ℝ) ≤ c * s := by
    linarith [(div_le_iff₀ hc).mp hB]
  have h₃ : (N : ℝ) * p * s ≤ (c / 4) * s ^ 12 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)) (show 0 ≤ s by linarith)
    have h' := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ s ^ 3 by positivity)
    have hx : s ^ 4 ≤ s ^ 12 := pow_le_pow_right₀ hs (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
  have h₄ : s ^ 8 ≤ s ^ 12 := pow_le_pow_right₀ hs (by norm_num)
  nth_rw 1 [← Real.exp_log hb]
  rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.rpow_natCast, ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left h₄ hc.le]

theorem exceptionalRootBound {b c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) {N p : ℕ}
    (hpos : 0 < p) (hs : 1 ≤ Real.log b) (hB : 8 * (N : ℝ) / c ≤ Real.log b)
    (hb : 0 < b) (hp : (p : ℝ) ≤ 2 * Real.log b ^ (3 / 2 : ℝ))
    {M : ℝ} (hM : 1 ≤ M) (hMb : M ≤ b ^ N) {δ : ℝ≥0∞}
    (hδ : δ ≤ ENNReal.ofReal (K * Real.exp (-c * Real.log b ^ 12))) :
    (ENNReal.ofReal (4 * M ^ p) * δ ^ (1 / 2 : ℝ)) ^ (p : ℝ)⁻¹ ≤
      ENNReal.ofReal (4 * Real.sqrt K * Real.exp (-(c / 4) * Real.log b ^ 8 / p)) := by
  have hK₀ : 0 ≤ K := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have hinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hK₁ : 1 ≤ 4 * Real.sqrt K := by
    have h := Real.sqrt_le_sqrt hK
    rw [Real.sqrt_one] at h
    linarith
  have hp₁ : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
  rw [ENNReal.ofReal_mul (show 0 ≤ 4 * Real.sqrt K by positivity)]
  calc
    _ ≤ (ENNReal.ofReal (4 * M ^ p) *
        (ENNReal.ofReal (K * Real.exp (-c * Real.log b ^ 12))) ^ (1 / 2 : ℝ)) ^
        (p : ℝ)⁻¹ := ENNReal.rpow_le_rpow
          (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hδ (by norm_num))) hinv
    _ ≤ (ENNReal.ofReal (4 * Real.sqrt K) *
          ENNReal.ofReal (Real.exp (-(c / 4) * Real.log b ^ 8))) ^ (p : ℝ)⁻¹ := by
      apply ENNReal.rpow_le_rpow _ hinv
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow hK₀ (Real.exp_pos _).le, ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM₀ hMb p)
        (Real.rpow_nonneg (Real.exp_pos _).le _)).trans (exponentialError hc hs hB hb hp)
      calc
        _ = (4 * Real.sqrt K) * (M ^ p * Real.exp (-c * Real.log b ^ 12) ^ (1 / 2 : ℝ)) :=
          by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hinv,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hinv,
        ← Real.exp_mul, ← div_eq_mul_inv]
      have hK₂ : 1 ≤ ENNReal.ofReal (4 * Real.sqrt K) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hK₁
      exact mul_le_mul'
        ((ENNReal.rpow_le_rpow_of_exponent_le hK₂ hp₁).trans_eq (ENNReal.rpow_one _)) le_rfl

theorem chordStrengthBounds {n L J : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} {P Dlog H C β : ℝ} {b B : ℕ → ℝ}
    (hs : LocChordScales s L P Dlog H C β b B) (hH : 2 ≤ H) (hJ : J ≤ s.N) :
    1 ≤ 4 + 2 * stiffGamma n L ∧
    (∀ i ≤ J, 1 ≤ b i) ∧
    ∀ i < J, b i ≤ (4 + 2 * stiffGamma n L) * b (i + 1) ∧ b (i + 1) ≤ 4 * b i := by
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL'))
      (by positivity)
  have hh (i : ℕ) : 2 ≤ s.h i := by
    unfold StepScales.h stepH
    rw [show s.H = H from congrArg StepScales.H hs.1,
      show s.L = L from congrArg StepScales.L hs.1]
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (s.N - i))]
  have hb (i : ℕ) (hi : i ≤ J) : 1 ≤ b i :=
    (by linarith [hh i] : 1 ≤ s.h i / 2).trans (hs.2.2.2 i (hi.trans hJ)).1.1
  refine ⟨by linarith, hb, ?_⟩
  intro i hi
  have hi₁ : i + 1 ≤ J := by omega
  have hj : s.N - i = (s.N - (i + 1)) + 1 := by omega
  have he : s.h i = s.h (i + 1) + stiffGamma n L := by
    unfold StepScales.h stepH
    rw [hj, Nat.cast_add, Nat.cast_one, show s.L = L from congrArg StepScales.L hs.1]
    ring
  have h₁ := (hs.2.2.2 i (by omega)).1
  have h₂ := (hs.2.2.2 (i + 1) (hi₁.trans hJ)).1
  refine ⟨?_, ?_⟩
  · have h := mul_nonneg hγ (sub_nonneg.mpr (hb _ hi₁))
    linarith [h₁.2, h₂.1, he, show (4 + 2 * stiffGamma n L) * b (i + 1) =
        4 * b (i + 1) + 2 * (stiffGamma n L * b (i + 1)) by ring]
  · linarith [h₂.2, h₁.1, he]

end SigmaModel.LocFreeMoment
