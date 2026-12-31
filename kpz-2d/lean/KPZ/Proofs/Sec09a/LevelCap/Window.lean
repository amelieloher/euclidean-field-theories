module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Arithmetic of the window in (9.10) and of the displacement bounds

Source: Section 9.3: "`0.9 + 3/32 < 1`, so `u + 2⌈u e^{3ℓ/32}⌉ < s e^ℓ`
for `4 ≤ u ≤ 6 s̄`", for `ℓ` large. Only exponentials are involved.
-/

public section

namespace KPZ.LevelCapAux

/-- For `ℓ ≥ 20000`, `e^{ℓ/160} ≥ 100`. -/
theorem exp_div_160 {ℓ : ℝ} (h : 20000 ≤ ℓ) : 100 ≤ Real.exp (ℓ / 160) := by
  have := Real.add_one_le_exp (ℓ / 160)
  linarith

/-- `e^{0.9ℓ} · e^{3ℓ/32} · e^{ℓ/160} = e^ℓ`. -/
theorem exp_split (ℓ : ℝ) :
    Real.exp (0.9 * ℓ) * Real.exp (3 * (ℓ / 32)) * Real.exp (ℓ / 160) = Real.exp ℓ := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  norm_num
  ring

/-- The window of (9.10): for `ℓ ≥ 20000`, `s ≥ 4` and `u ≤ 6 s e^{0.9ℓ}`,
`u + 2⌈u e^{3(ℓ/32)}⌉ < s e^ℓ`. -/
theorem window_lt {ℓ s u : ℝ} (hℓ : 20000 ≤ ℓ) (hs : 4 ≤ s) (hu0 : 0 ≤ u)
    (hu : u ≤ 6 * (s * Real.exp (0.9 * ℓ))) :
    u + 2 * (⌈u * Real.exp (3 * (ℓ / 32))⌉ : ℝ) < s * Real.exp ℓ := by
  have hX : 1 ≤ Real.exp (0.9 * ℓ) := Real.one_le_exp (by linarith)
  have hY : 1 ≤ Real.exp (3 * (ℓ / 32)) := Real.one_le_exp (by linarith)
  have hZ := exp_div_160 hℓ
  have hc := Int.ceil_lt_add_one (u * Real.exp (3 * (ℓ / 32)))
  rw [← exp_split ℓ]
  set X := Real.exp (0.9 * ℓ)
  set Y := Real.exp (3 * (ℓ / 32))
  set Z := Real.exp (ℓ / 160)
  have hp : 4 ≤ s * X * Y := by
    have : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le hX hY
    nlinarith
  have h1 : u * Y ≤ 6 * (s * X) * Y := mul_le_mul_of_nonneg_right hu (by linarith)
  have h2 : u ≤ u * Y := le_mul_of_one_le_right hu0 hY
  have h3 : s * X * Y * 100 ≤ s * X * Y * Z := mul_le_mul_of_nonneg_left hZ (by linarith)
  nlinarith

end KPZ.LevelCapAux
