module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Scale
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Exchange ratios on the square-root multiplicity scale

A bounded mass increment changes the exchange by a relative amount of
order the inverse square root of the block size. Its cumulative effect on
at most a constant times the square root many traversals is bounded.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem exp_neg_two_mul_le {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (1 - x) * (1 + 2 * x) := by
      nlinarith [mul_nonneg hx (sub_nonneg.mpr (show 2 * x ≤ 1 by linarith))]
    _ ≤ (1 - x) * Real.exp (2 * x) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (2 * x))
        (by linarith)

public theorem exchangeRatio_pow_lower {g : ℝ} (hg : 0 < g) {lo hi : ℝ}
    (horder : lo ≤ hi) (H : ℝ) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ lam ∈ Set.Icc lo hi,
      ∀ j : ℕ, (j : ℝ) ≤ H * Real.sqrt N →
        (b : ℝ≥0∞) ≤ ENNReal.ofReal (blockExchange g lam N / blockExchange g lo N) ^ j := by
  let c := (3 * g) ^ (1 / 2 : ℝ)
  let D := 2 * (hi - lo) / c
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hD : 0 ≤ D := div_nonneg (by linarith) hc.le
  let b := Real.toNNReal (Real.exp (-(2 * D * H)))
  refine ⟨b, Real.toNNReal_pos.mpr (Real.exp_pos _), ?_⟩
  have hsr : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(exchange_scale g lo).eventually (Ioi_mem_nhds
      (show (1 / 2 : ℝ) < 1 by norm_num)), hsr.eventually_ge_atTop (2 * D),
      eventually_gt_atTop 0] with N he hbig hN lam hlam j hj
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hex : (1 / 2 : ℝ) < (N : ℝ) * blockExchange g lo N := he
  have hlo : 0 < blockExchange g lo N := by
    exact pos_of_mul_pos_right (show 0 < (N : ℝ) * blockExchange g lo N by linarith) hn.le
  let x := D / Real.sqrt N
  have hx : 0 ≤ x := div_nonneg hD hs.le
  have hxhalf : x ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith)
  have heq : blockExchange g lam N / blockExchange g lo N =
      1 - ((lam - lo) / c) / (Real.sqrt N * ((N : ℝ) * blockExchange g lo N)) := by
    have hh : blockExchange g lo N - blockExchange g lam N =
        ((lam - lo) / c) / (Real.sqrt N * N) := by
      unfold blockExchange
      change ((1 - (8 + lo) / (c * Real.sqrt N)) / N) -
        ((1 - (8 + lam) / (c * Real.sqrt N)) / N) = _
      field_simp [hc.ne', hs.ne', hn.ne']
      ring
    field_simp [hn.ne', hs.ne', hlo.ne', hc.ne'] at hh ⊢
    linarith only [hh]
  have hratio : 1 - x ≤ blockExchange g lam N / blockExchange g lo N := by
    rw [heq]
    apply sub_le_sub_left
    change _ ≤ D / Real.sqrt N
    rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ hs.le
    have hden : 0 < (N : ℝ) * blockExchange g lo N := by linarith
    apply (div_le_iff₀ hden).mpr
    calc
      (lam - lo) / c ≤ (hi - lo) / c := by gcongr; exact hlam.2
      _ = D * (1 / 2) := by dsimp [D]; ring
      _ ≤ D * ((N : ℝ) * blockExchange g lo N) :=
        mul_le_mul_of_nonneg_left hex.le hD
  have hxp : x * (j : ℝ) ≤ D * H := by
    calc
      _ ≤ x * (H * Real.sqrt N) := mul_le_mul_of_nonneg_left hj hx
      _ = _ := by dsimp [x]; field_simp
  have hb : Real.exp (-(2 * D * H)) ≤
      (blockExchange g lam N / blockExchange g lo N) ^ j := by
    calc
      _ ≤ Real.exp (-(2 * x) * j) := Real.exp_le_exp.mpr (by linarith only [hxp])
      _ = Real.exp (-(2 * x)) ^ j := by rw [mul_comm (-(2 * x)), Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) ((exp_neg_two_mul_le hx hxhalf).trans hratio) _
  change ENNReal.ofReal (Real.exp (-(2 * D * H))) ≤ _
  rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ blockExchange g lam N / blockExchange g lo N)]
  exact ENNReal.ofReal_le_ofReal hb

end Phi44.Proofs.GPPSSupport
