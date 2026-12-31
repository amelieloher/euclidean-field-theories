module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# l.separatedtest, helper: the numbers

The side of the torus beats `4α` for `α` large (s.side gives `L ≥ exp((α/2 - β_* - κ log b)/κ)`), and the radii
`R̄ = ⌈R/ε_*⌉ + ⌈R_*⌉`, `a = ⌊ε_* R̄⌋` of the proof (13:395-399): `R̄ ≥ R_*`, `R ≤ a ≤ ε_* R̄`, `a + 1 + R < R̄`,
`R̄ ≤ K₁R` with `K₁ = 1/ε_* + R_* + 2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.SeparatedTest

/-- `exp((α/2 - B)/κ) > 4α` for `α ≥ A₀`. -/
theorem exp_beats {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ α : ℝ, A0 ≤ α → 4 * α < Real.exp ((α / 2 - B) / κ) := by
  refine ⟨1 + 4 * |B| + 128 * (κ * κ), by nlinarith [abs_nonneg B, mul_self_nonneg κ], fun α hα => ?_⟩
  have hB := le_abs_self B
  have hκκ := mul_self_nonneg κ
  set y := α / 4 / κ with hy
  have hα0 : 0 < α := by nlinarith [abs_nonneg B]
  have hy0 : 0 ≤ y := by positivity
  have hxy : y ≤ (α / 2 - B) / κ := by
    rw [hy]
    exact (div_le_div_iff_of_pos_right hκ).2 (by linarith)
  have hy32 : 32 * κ ≤ y := by
    rw [hy, le_div_iff₀ hκ]
    nlinarith [abs_nonneg B]
  have hky : κ * y = α / 4 := by
    rw [hy]
    field_simp
  have h4 : 4 * α ≤ y ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy32 hy0]
  have hx2 : y ^ 2 / 2 ≤ ((α / 2 - B) / κ) ^ 2 / 2 := by
    have := pow_le_pow_left₀ hy0 hxy 2
    linarith
  have hexp := Real.quadratic_le_exp_of_nonneg (hy0.trans hxy)
  linarith

/-- The radii of the proof. -/
theorem radii {εs Rs : ℝ} (hε : 0 < εs) (hε8 : εs ≤ 1 / 8) (hRs : 0 < Rs) {R Rb a : ℕ} (hR : 2 ≤ R)
    (hRb : Rb = ⌈(R : ℝ) / εs⌉₊ + ⌈Rs⌉₊) (ha : a = ⌊εs * Rb⌋₊) :
    Rs ≤ Rb ∧ R ≤ a ∧ (a : ℝ) ≤ εs * Rb ∧ a + 1 + R < Rb ∧ a ≤ Rb ∧
      (Rb : ℝ) ≤ (1 / εs + Rs + 2) * R := by
  have hR1 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have c1 : Rs ≤ (⌈Rs⌉₊ : ℝ) := Nat.le_ceil Rs
  have c2 : (R : ℝ) / εs ≤ (⌈(R : ℝ) / εs⌉₊ : ℝ) := Nat.le_ceil _
  have c3 : (⌈Rs⌉₊ : ℝ) < Rs + 1 := Nat.ceil_lt_add_one hRs.le
  have c4 : (⌈(R : ℝ) / εs⌉₊ : ℝ) < R / εs + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRbR : (Rb : ℝ) = ⌈(R : ℝ) / εs⌉₊ + ⌈Rs⌉₊ := by rw [hRb]; push_cast; ring
  have hRb0 : (0 : ℝ) ≤ Rb := Nat.cast_nonneg _
  have hRε : (R : ℝ) ≤ εs * Rb := by
    have : (R : ℝ) / εs ≤ Rb := by linarith [Nat.cast_nonneg (α := ℝ) ⌈Rs⌉₊]
    rw [div_le_iff₀ hε] at this
    linarith
  have haR : R ≤ a := by rw [ha]; exact Nat.le_floor hRε
  have hae : (a : ℝ) ≤ εs * Rb := by rw [ha]; exact Nat.floor_le (by positivity)
  have h8 : 8 * a ≤ Rb := by
    have : (8 * a : ℝ) ≤ Rb := by nlinarith
    exact_mod_cast this
  refine ⟨by linarith, haR, hae, by omega, by omega, ?_⟩
  have e : (R : ℝ) / εs = 1 / εs * R := by ring
  rw [hRbR]
  nlinarith

end YMFlow.M456.Proofs.SeparatedTest
