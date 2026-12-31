module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The choices of constants for CompactRegularFlowTests

P2:L1622–1632, L1645: the time of the mass flow and the radius ratio, then the rate, which makes
the squares large, then the penalty threshold, which makes the errors small.
-/

public section

namespace SigmaModel.CompactRegularFlowTests

/-- The time of the mass flow: it is short against the chart, against the Hölder bound of the
second derivative and against the mass of the square. Then the radius ratio of the squares. -/
theorem time_choice {κ C₁ τ : ℝ} (hκ : 0 < κ) (hC₁ : 0 < C₁) (hτ : 0 < τ) :
    ∃ tH θ : ℝ, 0 < tH ∧ tH ≤ 1 / 8 ∧ tH ≤ τ / 128 ∧ C₁ * √tH ≤ κ / 2 ∧ C₁ * tH ≤ 1 / 48 ∧
      0 < θ ∧ θ ≤ 1 / 4 ∧ 5 * θ ≤ Real.log (1 + κ * tH / (8 * C₁)) := by
  obtain ⟨tH, htH⟩ : ∃ t : ℝ, t = min (min (τ / 128) ((κ / (2 * C₁)) ^ 2))
    (min (1 / (48 * C₁)) (1 / 8)) := ⟨_, rfl⟩
  have htH0 : 0 < tH := by
    rw [htH]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have htτ : tH ≤ τ / 128 := by rw [htH]; exact (min_le_left _ _).trans (min_le_left _ _)
  have htκ : C₁ * √tH ≤ κ / 2 := by
    have h1 : √tH ≤ κ / (2 * C₁) := by
      rw [Real.sqrt_le_left (by positivity), htH]
      exact (min_le_left _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left h1 hC₁.le).trans_eq ?_
    field_simp
  have ht48 : C₁ * tH ≤ 1 / 48 := by
    have h1 : tH ≤ 1 / (48 * C₁) := by
      rw [htH]; exact (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_left h1 hC₁.le).trans_eq ?_
    field_simp
  have ht8 : tH ≤ 1 / 8 := by rw [htH]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hlog : 0 < Real.log (1 + κ * tH / (8 * C₁)) := by
    refine Real.log_pos ?_
    have : 0 < κ * tH / (8 * C₁) := by positivity
    linarith
  refine ⟨tH, min (1 / 4) (Real.log (1 + κ * tH / (8 * C₁)) / 5), htH0, ht8, htτ, htκ, ht48,
    lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  have := min_le_right (1 / 4 : ℝ) (Real.log (1 + κ * tH / (8 * C₁)) / 5)
  linarith

/-- The rate threshold: below it the squares of side `⌊θ/ω⌋` are large enough for the power
trace and for the errors of the far sites. -/
theorem rate_choice {θ A a D : ℝ} (hθ : 0 < θ) (hA : 0 < A) (ha : 0 < a) (hD : 0 < D) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
      2 ≤ ⌊θ / ω⌋₊ ∧ ω * ⌊θ / ω⌋₊ ≤ θ ∧ ω ≤ θ ∧ 72 ≤ A * √(⌊θ / ω⌋₊ : ℝ) ∧
      D * (√(⌊θ / ω⌋₊ : ℝ))⁻¹ ≤ a * A / 2 := by
  obtain ⟨L, hL⟩ := exists_nat_ge (max 2 (max ((72 / A) ^ 2) ((2 * D / (a * A)) ^ 2)))
  refine ⟨min (θ / (L + 1)) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun ω hω hωle => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊θ / ω⌋₊ := ⟨_, rfl⟩
  rw [← hl]
  have hωL : (L : ℝ) + 1 ≤ θ / ω := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < L + 1)).mp (hωle.trans (min_le_left _ _))
    rw [le_div_iff₀ hω]
    linarith
  have hLl : L ≤ l := by
    rw [hl]
    exact Nat.le_floor (by linarith)
  have hLl' : (L : ℝ) ≤ l := by exact_mod_cast hLl
  have hl2 : 2 ≤ l := by
    have : (2 : ℝ) ≤ L := (le_max_left _ _).trans hL
    exact le_trans (by exact_mod_cast this) hLl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hωl : ω * l ≤ θ := by
    have h1 : (l : ℝ) ≤ θ / ω := by
      rw [hl]; exact Nat.floor_le (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ hω).mp h1
  have hωθ : ω ≤ θ := by
    refine le_trans (le_mul_of_one_le_right hω.le ?_) hωl
    exact_mod_cast (show 1 ≤ l by omega)
  have hsqrt (X : ℝ) (hX : 0 ≤ X) (h : X ^ 2 ≤ L) : X ≤ √(l : ℝ) :=
    (Real.le_sqrt hX hl0.le).mpr (h.trans hLl')
  refine ⟨hl2, hωl, hωθ, ?_, ?_⟩
  · have h1 := hsqrt (72 / A) (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
    have h2 := (div_le_iff₀ hA).mp h1
    linarith
  · have h1 := hsqrt (2 * D / (a * A)) (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
    have h2 := (div_le_iff₀ (by positivity : 0 < a * A)).mp h1
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hl0)]
    linarith

/-- The penalty threshold: the error `E δ^{1/4}` is below the four margins. -/
theorem error_choice {E A a κ t n : ℝ} (hE : 0 < E) (hA : 0 < A) (ha : 0 < a) (hκ : 0 < κ)
    (ht : 0 < t) (hn : 0 < n) :
    ∃ ε δ₀ : ℝ, 0 < δ₀ ∧ ε ≤ A ∧ n * ε ≤ a * A / 4 ∧ ε ≤ κ * A / 4 ∧ ε ≤ κ * A * t / 16 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → E * √(√(4 * δ)) ≤ ε := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min A (min (a * A / (4 * n))
    (min (κ * A / 4) (κ * A * t / 16))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min hA (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε, (ε / E) ^ 4 / 4, by positivity, ?_, ?_, ?_, ?_, fun δ hδ hle => ?_⟩
  · rw [hε]; exact min_le_left _ _
  · have h1 : ε ≤ a * A / (4 * n) := by
      rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)).mp h1
    linarith
  · rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · have h1 : √(√(4 * δ)) ≤ ε / E := by
      rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity),
        show ((ε / E) ^ 2) ^ 2 = (ε / E) ^ 4 by ring]
      linarith
    refine (mul_le_mul_of_nonneg_left h1 hE.le).trans_eq ?_
    field_simp

end SigmaModel.CompactRegularFlowTests
