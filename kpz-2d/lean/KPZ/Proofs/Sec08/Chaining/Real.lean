module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The real-number identity of one level of the chaining lemma

`(B 2^{αj})^{1/q} · (B 2^{-j/α} r₀) = B^{1+1/q} r₀ ρ^j` with `ρ = 2^{α/q - 1/α}`, and `ρ < 1`
when `q = p + α²` with `p > 0`.
-/

namespace KPZ.Chaining

/-- The geometric ratio of the chaining series. -/
public noncomputable def ratio (α q : ℝ) : ℝ := (2 : ℝ) ^ (α / q - 1 / α)

public theorem ratio_pos (α q : ℝ) : 0 < ratio α q := Real.rpow_pos_of_pos (by norm_num) _

public theorem ratio_lt_one {α p : ℝ} (hα : 1 ≤ α) (hp : 1 ≤ p) : ratio α (p + α ^ 2) < 1 := by
  unfold ratio
  have hα0 : 0 < α := by linarith
  have h : α / (p + α ^ 2) - 1 / α < 0 := by
    rw [sub_neg, div_lt_div_iff₀ (by positivity) hα0]
    nlinarith
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h

public theorem level_identity {α B q r₀ : ℝ} (hB : 0 < B) (j : ℕ) :
    (B * (2 : ℝ) ^ (α * j)) ^ (1 / q) * (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀) =
      B ^ (1 + 1 / q) * r₀ * ratio α q ^ j := by
  unfold ratio
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.mul_rpow hB.le (Real.rpow_nonneg h2.le _), ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast, ← Real.rpow_mul h2.le, Real.rpow_add hB, Real.rpow_one]
  have : (2 : ℝ) ^ (α * j * (1 / q)) * (2 : ℝ) ^ (-((j : ℝ) / α)) =
      (2 : ℝ) ^ ((α / q - 1 / α) * j) := by
    rw [← Real.rpow_add h2]
    congr 1
    ring
  calc B ^ (1 / q) * (2 : ℝ) ^ (α * j * (1 / q)) * (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀)
      = B ^ (1 / q) * B * r₀ * ((2 : ℝ) ^ (α * j * (1 / q)) * (2 : ℝ) ^ (-((j : ℝ) / α))) := by
        ring
    _ = _ := by rw [this]; ring

end KPZ.Chaining
