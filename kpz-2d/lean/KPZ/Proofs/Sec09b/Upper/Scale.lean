module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Proposition 9.25: from one factor of two to the power law

The last two paragraphs of the proof of
Proposition 9.25. A function `A ≥ 1` on `[2, ∞)` with the square-root bound
`A(T) ≤ C (T/S)^{1/2} A(S)` and the gain `A(Ns) ≤ ½ √N A(s)` for `s ≥ S₀` satisfies
`A(T)/A(S) ≤ K (T/S)^{c_*}` with `c_* = 1/2 - log 2 / log N < 1/2`.
-/

public section

namespace KPZ.Upper

/-- The exponent `c_* = 1/2 - log 2 / log N₀` of the proof of Proposition 9.25. -/
noncomputable def cStarOf (N : ℕ) : ℝ := 1 / 2 - Real.log 2 / Real.log N

theorem cStarOf_lt (N : ℕ) (hN : 16 ≤ N) : cStarOf N < 1 / 2 := by
  have h1 : (1 : ℝ) < N := by
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := Real.log_pos h1
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold cStarOf
  have : 0 < Real.log 2 / Real.log N := div_pos h2 this
  linarith

theorem cStarOf_nonneg (N : ℕ) (hN : 16 ≤ N) : 0 ≤ cStarOf N := by
  have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < Real.log N := Real.log_pos (by linarith)
  have h4 : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have h4' : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold cStarOf
  have : Real.log 2 / Real.log N ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

private theorem iterate_gain (A : ℝ → ℝ) (N : ℕ) (S₀ : ℝ) (hS₀ : 0 ≤ S₀)
    (hN : 1 ≤ N)
    (hone : ∀ s, S₀ ≤ s → A (N * s) ≤ 1 / 2 * Real.sqrt N * A s) :
    ∀ i : ℕ, ∀ s, S₀ ≤ s → A ((N : ℝ) ^ i * s) ≤ (1 / 2 * Real.sqrt N) ^ i * A s := by
  intro i
  induction i with
  | zero => intro s _; simp
  | succ i ih =>
    intro s hs
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : S₀ ≤ (N : ℝ) ^ i * s := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ i := one_le_pow₀ hN1
      nlinarith
    have := hone _ h1
    rw [show (N : ℝ) ^ (i + 1) * s = N * ((N : ℝ) ^ i * s) by ring, pow_succ]
    calc A (N * ((N : ℝ) ^ i * s)) ≤ 1 / 2 * Real.sqrt N * A ((N : ℝ) ^ i * s) := this
      _ ≤ 1 / 2 * Real.sqrt N * ((1 / 2 * Real.sqrt N) ^ i * A s) := by
        apply mul_le_mul_of_nonneg_left (ih s hs)
        positivity
      _ = (1 / 2 * Real.sqrt N) ^ i * (1 / 2 * Real.sqrt N) * A s := by ring

/-- The first case: `S₀ ≤ S ≤ T`. -/
private theorem ratio_of_large (A : ℝ → ℝ) (C : ℝ) (N : ℕ) (hN : 16 ≤ N) (S₀ : ℝ) (hS₀ : 2 ≤ S₀)
    (hA : ∀ r, 2 ≤ r → 1 ≤ A r) (hC0 : 0 ≤ C)
    (hC : ∀ S T, 2 ≤ S → S ≤ T → A T ≤ C * (T / S) ^ (1 / 2 : ℝ) * A S)
    (hone : ∀ s, S₀ ≤ s → A (N * s) ≤ 1 / 2 * Real.sqrt N * A s)
    (S T : ℝ) (hS : S₀ ≤ S) (hST : S ≤ T) :
    A T ≤ 2 * C * (T / S) ^ cStarOf N * A S := by
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hS2 : 2 ≤ S := le_trans hS₀ hS
  have hSpos : 0 < S := by linarith
  set x : ℝ := T / S with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hSpos]; linarith
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx1 (by linarith : (1 : ℝ) < N)
  have hNi : (1 : ℝ) ≤ (N : ℝ) ^ i := one_le_pow₀ (by linarith)
  have hS' : S ≤ (N : ℝ) ^ i * S := by nlinarith
  have hS'T : (N : ℝ) ^ i * S ≤ T := by
    have : (N : ℝ) ^ i * S ≤ x * S := by nlinarith
    rwa [hx, div_mul_cancel₀ _ hSpos.ne'] at this
  have hq : Real.sqrt ((N : ℝ) ^ i) = Real.sqrt N ^ i := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt hNpos.le]
  have hqpos : 0 < Real.sqrt ((N : ℝ) ^ i) := Real.sqrt_pos.2 (by linarith)
  have hxq : (x / (N : ℝ) ^ i) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) ^ i) := by
    rw [Real.div_rpow (by linarith) (by positivity), Real.sqrt_eq_rpow]
  have hTS : T / ((N : ℝ) ^ i * S) = x / (N : ℝ) ^ i := by
    rw [hx]; field_simp
  have h1 := hC ((N : ℝ) ^ i * S) T (by linarith) hS'T
  have h2 := iterate_gain A N S₀ (by linarith) (by omega) hone i S hS
  rw [hTS, hxq] at h1
  -- the gain of `x ^ λ`
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  set lam : ℝ := Real.log 2 / Real.log N with hlam
  have hNlam : (N : ℝ) ^ lam = 2 := by
    rw [Real.rpow_def_of_pos hNpos, hlam, mul_div_cancel₀ _ hlogN.ne', Real.exp_log (by norm_num)]
  have hxlam : x ^ lam ≤ 2 ^ (i + 1) := by
    have hl0 : 0 ≤ lam := div_nonneg (Real.log_nonneg (by norm_num)) hlogN.le
    calc x ^ lam ≤ ((N : ℝ) ^ (i + 1)) ^ lam := Real.rpow_le_rpow (by linarith) hi2.le hl0
      _ = ((N : ℝ) ^ lam) ^ (i + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm, Real.rpow_mul hNpos.le,
          Real.rpow_natCast]
      _ = 2 ^ (i + 1) := by rw [hNlam]
  have hxlpos : 0 < x ^ lam := Real.rpow_pos_of_pos (by linarith) _
  have hxc : x ^ cStarOf N = x ^ (1 / 2 : ℝ) / x ^ lam := by
    unfold cStarOf
    rw [← hlam, Real.rpow_sub (by linarith)]
  have hkey : (1 / 2 : ℝ) ^ i * x ^ lam ≤ 2 := by
    calc (1 / 2 : ℝ) ^ i * x ^ lam ≤ (1 / 2 : ℝ) ^ i * 2 ^ (i + 1) := by gcongr
      _ = 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hAS : 0 ≤ A S := by linarith [hA S hS2]
  have hxh : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  calc A T ≤ C * (x ^ (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) ^ i)) * A ((N : ℝ) ^ i * S) := h1
    _ ≤ C * (x ^ (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) ^ i)) *
          ((1 / 2 * Real.sqrt N) ^ i * A S) := by
        apply mul_le_mul_of_nonneg_left h2
        positivity
    _ = C * x ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ i * A S) := by
        rw [hq, mul_pow]; field_simp
    _ ≤ 2 * C * (x ^ (1 / 2 : ℝ) / x ^ lam) * A S := by
        rw [show 2 * C * (x ^ (1 / 2 : ℝ) / x ^ lam) * A S
          = C * x ^ (1 / 2 : ℝ) * (2 / x ^ lam * A S) by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hAS
        rw [le_div_iff₀ hxlpos]; exact hkey
    _ = 2 * C * x ^ cStarOf N * A S := by rw [hxc]

/-- The constant `K` of the power law: `2C + B₀ + 2C B₀` with `B₀ = C (S₀/2)^{1/2} B`. -/
noncomputable def powerLawConst (C S₀ B : ℝ) : ℝ :=
  2 * C + C * (S₀ / 2) ^ (1 / 2 : ℝ) * B + 2 * C * (C * (S₀ / 2) ^ (1 / 2 : ℝ) * B)

/-- The ratio bound for all `T ≥ S ≥ 2`, from the gain at scales `s ≥ S₀`. -/
theorem ratio_bound (A : ℝ → ℝ) (C : ℝ) (N : ℕ) (hN : 16 ≤ N) (S₀ B : ℝ) (hS₀ : 2 ≤ S₀)
    (hA : ∀ r, 2 ≤ r → 1 ≤ A r) (hC0 : 0 ≤ C) (hB : A 2 ≤ B)
    (hC : ∀ S T, 2 ≤ S → S ≤ T → A T ≤ C * (T / S) ^ (1 / 2 : ℝ) * A S)
    (hone : ∀ s, S₀ ≤ s → A (N * s) ≤ 1 / 2 * Real.sqrt N * A s)
    (S T : ℝ) (hS : 2 ≤ S) (hST : S ≤ T) :
    A T / A S ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N := by
  have hc0 := cStarOf_nonneg N hN
  have hAS := hA S hS
  have hB1 : 1 ≤ B := le_trans (hA 2 le_rfl) hB
  have hSpos : 0 < S := by linarith
  have hx1 : 1 ≤ T / S := by rw [le_div_iff₀ hSpos]; linarith
  have hxc : 1 ≤ (T / S) ^ cStarOf N := Real.one_le_rpow hx1 hc0
  set B₀ : ℝ := C * (S₀ / 2) ^ (1 / 2 : ℝ) * B with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- the bound on `[2, S₀]`
  have hsmall : ∀ r, 2 ≤ r → r ≤ S₀ → A r ≤ B₀ := by
    intro r hr hrS
    calc A r ≤ C * (r / 2) ^ (1 / 2 : ℝ) * A 2 := hC 2 r le_rfl hr
      _ ≤ C * (S₀ / 2) ^ (1 / 2 : ℝ) * B := by
        have h1 : (r / 2) ^ (1 / 2 : ℝ) ≤ (S₀ / 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have h2 : 0 ≤ A 2 := by linarith [hA 2 le_rfl]
        have h3 : 0 ≤ (r / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
        calc C * (r / 2) ^ (1 / 2 : ℝ) * A 2 ≤ C * (S₀ / 2) ^ (1 / 2 : ℝ) * A 2 := by gcongr
          _ ≤ C * (S₀ / 2) ^ (1 / 2 : ℝ) * B := by gcongr
  have hK : powerLawConst C S₀ B = 2 * C + B₀ + 2 * C * B₀ := rfl
  rw [div_le_iff₀ (by linarith)]
  by_cases hS0 : S₀ ≤ S
  · have := ratio_of_large A C N hN S₀ hS₀ hA hC0 hC hone S T hS0 hST
    have hKc : 2 * C ≤ powerLawConst C S₀ B := by rw [hK]; nlinarith
    calc A T ≤ 2 * C * (T / S) ^ cStarOf N * A S := this
      _ ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N * A S := by gcongr
  · push Not at hS0
    by_cases hT0 : T ≤ S₀
    · have h1 := hsmall T (by linarith) hT0
      have hKc : B₀ ≤ powerLawConst C S₀ B := by rw [hK]; nlinarith
      calc A T ≤ B₀ := h1
        _ ≤ powerLawConst C S₀ B * 1 * 1 := by nlinarith
        _ ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N * A S := by
          have hKnn : 0 ≤ powerLawConst C S₀ B := by linarith
          have h3 : 0 ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N := by positivity
          calc powerLawConst C S₀ B * 1 * 1 ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N * 1 := by
                gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left hAS h3
    · push Not at hT0
      have h1 := ratio_of_large A C N hN S₀ hS₀ hA hC0 hC hone S₀ T le_rfl hT0.le
      have h2 := hsmall S₀ hS₀ le_rfl
      have hS₀pos : 0 < S₀ := by linarith
      have hTpos : 0 < T := by linarith
      have hxx : (T / S₀) ^ cStarOf N ≤ (T / S) ^ cStarOf N :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by linarith) hSpos hS0.le) hc0
      have hKc : 2 * C * B₀ ≤ powerLawConst C S₀ B := by rw [hK]; nlinarith
      have hT1 : 0 ≤ (T / S₀) ^ cStarOf N := Real.rpow_nonneg (by positivity) _
      calc A T ≤ 2 * C * (T / S₀) ^ cStarOf N * A S₀ := h1
        _ ≤ 2 * C * (T / S₀) ^ cStarOf N * B₀ := by gcongr
        _ = 2 * C * B₀ * (T / S₀) ^ cStarOf N * 1 := by ring
        _ ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N * A S := by
          have h0 : 0 ≤ 2 * C * B₀ := by positivity
          have hKnn : 0 ≤ powerLawConst C S₀ B := by linarith
          have h3 : 0 ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N := by positivity
          calc 2 * C * B₀ * (T / S₀) ^ cStarOf N * 1
              ≤ powerLawConst C S₀ B * (T / S) ^ cStarOf N * 1 := by gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left hAS h3

end KPZ.Upper
