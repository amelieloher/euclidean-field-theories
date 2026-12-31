module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The complete-block exchange and two-source scales -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem exchange_scale (g lam : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * blockExchange g lam N) atTop (𝓝 1) := by
  let a := (8 + lam) / (3 * g) ^ (1 / 2 : ℝ)
  have hinv : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul a)
  have ht : Tendsto (fun N : ℕ => 1 - a * (Real.sqrt N)⁻¹) atTop (𝓝 1) := by simpa using h
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold blockExchange
  rw [mul_div_cancel₀ _ hn]
  simp [a, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

public theorem twoMarkRatio (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) :
    Tendsto (fun N : ℕ => Real.sqrt N *
      (blockMass g lam N (blockMarks N 0 2) / blockMass g lam N ∅).toReal)
      atTop (𝓝 (singleMoment g lam 2 / ((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2)) := by
  let c := (3 * g) ^ (-(1 / 4) : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ((hMom g hg lam 2).2.2.2.div_const (c ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
    norm_num
  rw [spinScale_mul_eq N hN, mul_pow, hp]
  change c ^ 2 * _ * _ / c ^ 2 = _
  rw [mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hc.ne')]

end Phi44.Proofs.GPPSSupport
