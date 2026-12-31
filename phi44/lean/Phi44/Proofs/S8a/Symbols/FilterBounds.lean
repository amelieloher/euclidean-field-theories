module

public import Phi44.Proofs.S8a.Symbols.AliasWeights
import Phi44.Proofs.S8a.Symbols.StripDerivatives
import Phi44.Proofs.S7.Ref.HolomorphicBall

/-!
# Real block factors and their momentum derivatives

These are the block-factor estimates of paper line 1725. The derivative
bound follows by applying the complex block-factor estimate on a fixed
ball and restricting its Lipschitz bound to the real momenta.
-/

open Filter Metric Complex

namespace Phi44.Proofs.Symbols

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem aliasFactor_abs_le_one {s : ℕ} [NeZero s] (p : ℝ) :
    |aliasFactor s p| ≤ 1 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [aliasFactor]
  split_ifs with h
  · have hc : |Real.cos (p / 2)| = 1 := by
      have hc := Real.sin_sq_add_cos_sq (p / 2)
      rw [h, zero_pow two_ne_zero, zero_add] at hc
      have hsq : |Real.cos (p / 2)| ^ 2 = 1 := (sq_abs _).trans hc
      nlinarith only [hsq, abs_nonneg (Real.cos (p / 2))]
    rw [abs_div, hc, div_one]
    exact Real.abs_cos_le_one _
  · rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr h)),
      show (s : ℝ) * p / 2 = (s : ℝ) * (p / 2) by ring, one_mul]
    exact abs_sin_nat_mul s (p / 2)

public theorem aliasF_abs_le_one {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : |aliasF s q k| ≤ 1 := by
  rw [aliasF, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => aliasFactor_abs_le_one _

end Phi44.Proofs.Symbols
