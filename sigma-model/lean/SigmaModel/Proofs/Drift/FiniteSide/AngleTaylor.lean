module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor

/-!
# Extracting even quadratic angle coefficients in `DriftFiniteSide`

The termwise polynomial test at L2664–L2666 uses the coefficient of a common
scalar tilt. The remainders of the higher-degree terms vanish in this test.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter Set
open scoped Topology

theorem even_second_of_quotient {f : ℝ → ℝ} {z : ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : f 0 = 0) (he : Function.Even f)
    (hlim : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 z)) :
    iteratedDeriv 2 f 0 = 2 * z := by
  have hd : deriv f 0 = 0 := by
    have h := congrArg (fun g : ℝ → ℝ => deriv g 0) (funext he)
    rw [deriv_comp_neg, neg_zero] at h
    linarith only [h]
  have hT (t : ℝ) :
      taylorWithinEval f 2 univ 0 t = (iteratedDeriv 2 f 0 / 2) * t ^ 2 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, iteratedDerivWithin_univ, iteratedDeriv_zero,
      iteratedDeriv_one, hf₀, hd, Nat.factorial]
    ring
  have ht := taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hf.contDiffOn
  rw [nhdsWithin_univ] at ht
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have heq : (fun t => f t / t ^ 2 - iteratedDeriv 2 f 0 / 2) =ᶠ[𝓝[>] 0]
      (fun t => ((t - 0) ^ 2)⁻¹ • (f t - taylorWithinEval f 2 univ 0 t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : (0 : ℝ) < t := ht
    rw [hT, sub_zero, smul_eq_mul]
    field_simp [ht₀.ne']
  have h₁ := (hlim.sub (tendsto_const_nhds (x := iteratedDeriv 2 f 0 / 2))).congr' heq
  have h₂ := tendsto_nhds_unique ht' h₁
  linarith only [h₂]

end SigmaModel.DriftFiniteSide
