module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 9.21: from the energy bound to `A(T) ≤ C (T/S)^{1/2} A(S)`

Source: the proof of Lemma 9.21: "For `T ≥ S ≥ 4` we round `T` up to `nS` with
`n = ⌈T/S⌉`. Proposition 9.17 and the variance bound give
`A(T) ≤ C A(nS) ≤ C √n A(S) ≤ C (T/S)^{1/2} A(S)`. For `2 ≤ S < 4` and `T ≥ S`, Lemma 8.6
gives `A(T) ≤ C √T`, which suffices since `A(S) ≥ 1`."

An abstract form: `A : ℝ → ℝ` with `A ≥ 1`, the monotonicity `c A(T) ≤ A(T')` for `2 ≤ T ≤ T'`
(Proposition 9.17 at `(T, T')`, since `(T'/T)^δ ≥ 1`), the bound `A(ns) ≤ 1 + √(E n) A(s)` for
`s ≥ 4` (from `Var ≤ ℰ ≤ E n A(s)²`), and the rough bound `A(T) ≤ 1 + R √T`.
-/

public section

namespace KPZ.Centring

/-- **Growth of `A` over a ratio of times.** -/
theorem growth_ratio_bound {A : ℝ → ℝ} {c E R : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hA : ∀ r, 1 ≤ A r) (hlow : ∀ T T', 2 ≤ T → T ≤ T' → c * A T ≤ A T')
    (henergy : ∀ (s : ℝ) (n : ℕ), 4 ≤ s → 1 ≤ n →
      A (n * s) ≤ 1 + Real.sqrt (E * n * A s ^ 2))
    (hrough : ∀ T, 2 ≤ T → A T ≤ 1 + R * Real.sqrt T) :
    ∀ S T : ℝ, 2 ≤ S → S ≤ T →
      A T ≤ max (c⁻¹ * (1 + Real.sqrt E) * Real.sqrt 2) (2 * (1 + R)) * (T / S) ^ (1 / 2 : ℝ) * A S := by
  intro S T hS hST
  have hS0 : 0 < S := by linarith
  have hT0 : 0 < T := by linarith
  have hratio : 1 ≤ T / S := by rw [le_div_iff₀ hS0]; linarith
  have hsq : (T / S) ^ (1 / 2 : ℝ) = Real.sqrt (T / S) := (Real.sqrt_eq_rpow _).symm
  rw [hsq]
  have hAS := hA S
  have hsqr : 0 ≤ Real.sqrt (T / S) := Real.sqrt_nonneg _
  by_cases h4 : 4 ≤ S
  · -- round `T` up to `n S`
    set n : ℕ := ⌈T / S⌉₊ with hn
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by
      rw [hn]; exact (Nat.ceil_pos.2 (by positivity)).ne')
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hTn : T / S ≤ n := Nat.le_ceil _
    have hnT : (n : ℝ) < T / S + 1 := Nat.ceil_lt_add_one (by positivity)
    have hTnS : T ≤ n * S := by
      have := (div_le_iff₀ hS0).1 hTn
      linarith
    have h1 : c * A T ≤ A (n * S) := hlow T (n * S) (by linarith) hTnS
    have h2 := henergy S n h4 hn1
    have h3 : Real.sqrt (E * n * A S ^ 2) = Real.sqrt E * Real.sqrt n * A S := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hE, Real.sqrt_sq (by linarith)]
    have h5 : Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt (T / S) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h6 : 1 ≤ Real.sqrt n * A S := by
      have : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1'
      nlinarith
    have h7 : A (n * S) ≤ (1 + Real.sqrt E) * (Real.sqrt n * A S) := by
      rw [h3] at h2
      nlinarith [Real.sqrt_nonneg E]
    have h8 : (1 + Real.sqrt E) * (Real.sqrt n * A S) ≤
        (1 + Real.sqrt E) * (Real.sqrt 2 * Real.sqrt (T / S) * A S) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right h5 (by linarith)
    have h9 : A T ≤ c⁻¹ * ((1 + Real.sqrt E) * (Real.sqrt 2 * Real.sqrt (T / S) * A S)) := by
      calc A T ≤ c⁻¹ * A (n * S) := by
            rw [le_inv_mul_iff₀ hc]; linarith
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity)
    calc A T ≤ c⁻¹ * ((1 + Real.sqrt E) * (Real.sqrt 2 * Real.sqrt (T / S) * A S)) := h9
      _ = (c⁻¹ * (1 + Real.sqrt E) * Real.sqrt 2) * Real.sqrt (T / S) * A S := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqr) (by linarith)
  · -- `2 ≤ S < 4`: the rough bound
    have hS4 : S < 4 := not_le.1 h4
    have hsS : Real.sqrt S ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hS4.le
    have hsT : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; linarith
    have hTsplit : Real.sqrt T = Real.sqrt (T / S) * Real.sqrt S := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have h1 := hrough T (by linarith)
    have h2 : A T ≤ (1 + R) * Real.sqrt T := by nlinarith
    have h3 : (1 + R) * Real.sqrt T ≤ (1 + R) * (Real.sqrt (T / S) * 2) := by
      rw [hTsplit]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact mul_le_mul_of_nonneg_left hsS hsqr
    calc A T ≤ (1 + R) * (Real.sqrt (T / S) * 2) := h2.trans h3
      _ = (2 * (1 + R)) * Real.sqrt (T / S) := by ring
      _ ≤ (2 * (1 + R)) * Real.sqrt (T / S) * A S := by
          have : 0 ≤ (2 * (1 + R)) * Real.sqrt (T / S) := by positivity
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hsqr) (by linarith)

end KPZ.Centring
