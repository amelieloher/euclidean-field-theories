module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Size absorption for Proposition 7.13, Step 6

The coefficient of the fifth derivative is bounded by the size at the
next level using the order of choices in paper lines 1513–1516.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- The factor from contraction is small once the block size is large.
The block-size-dependent factor is then small for sufficiently small energy. -/
public theorem ordFive_eventual_absorption {ζ : ℝ} (hζ : 0 < ζ) (C : ℝ) :
    ∀ᶠ b : ℕ in atTop, ∀ Cb : ℝ, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
      ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, C * (b : ℝ) ^ (-2 * ζ) + Cb * √ε ≤ 1 / 2 := by
  have hre : 0 < 2 * ζ := by linarith
  have hlim : Tendsto (fun b : ℕ => C * (b : ℝ) ^ (-2 * ζ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hre).comp tendsto_natCast_atTop_atTop).const_mul C
  filter_upwards [hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with b hb
  intro Cb
  have hlim' : Tendsto (fun ε : ℝ => max 0 Cb * √ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun x : ℝ => max 0 Cb * √x) (Set.Ioi 0) 0 :=
      (Real.continuous_sqrt.const_mul (max 0 Cb)).continuousWithinAt
    simpa only [ContinuousWithinAt, Real.sqrt_zero, mul_zero] using hc
  filter_upwards [hlim'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with ε₀ hε₀
  intro ε hε
  have hsize : Cb * √ε ≤ max 0 Cb * √ε₀ :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 Cb) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε.2) (le_max_left 0 Cb))
  linarith only [show C * (b : ℝ) ^ (-2 * ζ) < 1 / 4 from hb,
    show max 0 Cb * √ε₀ < 1 / 4 from hε₀, hsize]

/-- Passing from the incoming fifth-order size to the outgoing size in
line 1515. This includes zero envelopes. -/
public theorem ordFive_size_absorption {ε ε' E B X : ℝ} (hε : 0 ≤ ε)
    (hrel : 9 / 10 * ε ≤ ε') (hE : 0 ≤ E) (hB : B ≤ 1 / 2)
    (hX : X ≤ B * (ε ^ 2 * √ε) * E) :
    X ≤ ε' ^ 2 * √ε' * E := by
  have hnonneg : 0 ≤ (9 / 10 : ℝ) * ε := mul_nonneg (by norm_num) hε
  have hscale : 1 / 2 * (ε ^ 2 * √ε) ≤ ((9 / 10 : ℝ) * ε) ^ 2 * √((9 / 10 : ℝ) * ε) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    have hs : (9 / 10 : ℝ) ≤ √(9 / 10 : ℝ) := by
      conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc
      _ ≤ ((9 / 10 : ℝ) ^ 2 * (9 / 10)) * (ε ^ 2 * √ε) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ ((9 / 10 : ℝ) ^ 2 * √(9 / 10 : ℝ)) * (ε ^ 2 * √ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
      _ = _ := by ring
  exact hX.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hB (by positivity)).trans (hscale.trans
      (mul_le_mul (pow_le_pow_left₀ hnonneg hrel 2) (Real.sqrt_le_sqrt hrel)
        (Real.sqrt_nonneg _) (sq_nonneg _)))) hE)

end Phi44.Proofs
