module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Small-momentum lattice dispersion

The small-momentum symbol has leading term `|p|²`, uniformly near zero.
This comparison is used in the slow drift when passing from the lattice
symbol to the continuum Laplacian in paper lines 4956–4958.
-/

open Filter Topology

namespace Phi44.Proofs

private theorem ou_cos_symbol_sinc (x : ℝ) :
    2 * (1 - Real.cos x) = x ^ 2 * Real.sinc (x / 2) ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hs : Real.sin (x / 2) = Real.sinc (x / 2) * (x / 2) := by
    rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num)), div_mul_cancel₀ _ (by positivity)]
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (x / 2), congrArg (· ^ 2) hs]

/-- At sufficiently small momenta the dispersion error is at most an
arbitrary multiple of the Euclidean squared norm. -/
public theorem ou_latticeSymbol_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Fin 4 → ℝ, euclidNorm p ≤ δ →
      |latticeSymbol p - euclidNorm p ^ 2| ≤ ε * euclidNorm p ^ 2 := by
  have hc : Continuous (fun x : ℝ => Real.sinc x ^ 2) := Real.continuous_sinc.pow 2
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hcoord (k : Fin 4) : |p k| ≤ euclidNorm p := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    change |p k| ^ 2 ≤ (Real.sqrt (∑ i, p i ^ 2)) ^ 2
    rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ _)
  have he (k : Fin 4) : |Real.sinc (p k / 2) ^ 2 - 1| ≤ ε := by
    have hhalf : |(p k / 2)| < δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hδ, (hcoord k).trans hp]
    have hv := hδb (x := p k / 2) (by simpa only [Real.dist_eq, sub_zero] using hhalf)
    simpa only [Real.dist_eq, Real.sinc_zero, one_pow] using hv.le
  have hN : euclidNorm p ^ 2 = ∑ i, p i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hN, latticeSymbol, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ou_cos_symbol_sinc, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (he k) (sq_nonneg _)

end Phi44.Proofs
