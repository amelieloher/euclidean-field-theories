module

public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series01

/-!
# Uniform: distances on `ℤ⁴` and summability of exponentials

The triangle inequality for `pdist`, the comparison `|x| ≤ |bx|`, and the summability of
`e ↦ exp(-a |e|)` over the links of `ℤ⁴` (a product over the four coordinates).
-/

public section

namespace YMFlow.M1.Uniform

open YMFlow

/-- The convolution bound: `Σ_e J(e) g(e)` with `|J(e)| ≤ C e^{-c|e-y|}`, `|g(e)| ≤ C₀ e^{-c₀|e|}`. -/
theorem decay_sum {c c₀ C C₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (y : Pt ℤ) (J g : Link ℤ → ℝ)
    (hJ : ∀ e, |J e| ≤ C * Real.exp (-(c * (pdist e.1 y : ℝ))))
    (hg : ∀ e, |g e| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 0 : ℝ)))) :
    Summable (fun e => J e * g e) ∧
      |∑' e, J e * g e| ≤ (C * C₀ * ∑' e : Link ℤ, Real.exp (-(min c c₀ / 2 * (pdist e.1 0 : ℝ)))) *
        Real.exp (-(min c c₀ / 2 * (pdist y 0 : ℝ))) := by
  set μ := min c c₀ with hμ
  have hμpos : 0 < μ := lt_min hc hc₀
  have hS := Lib.Series.summable_exp_link (a := μ / 2) (by positivity)
  have hpt : ∀ e, |J e * g e| ≤
      C * C₀ * Real.exp (-(μ / 2 * (pdist y 0 : ℝ))) * Real.exp (-(μ / 2 * (pdist e.1 0 : ℝ))) := by
    intro e
    rw [abs_mul]
    have h1 := mul_le_mul (hJ e) (hg e) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    refine h1.trans ?_
    have hd := Lib.LatticeSym.pdist_triangle y e.1 0
    rw [Lib.LatticeSym.pdist_comm' y e.1] at hd
    have hd' : (pdist y 0 : ℝ) ≤ (pdist e.1 y : ℝ) + (pdist e.1 0 : ℝ) := by exact_mod_cast hd
    have hc1 : μ * (pdist e.1 y : ℝ) ≤ c * (pdist e.1 y : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have hc2 : μ * (pdist e.1 0 : ℝ) ≤ c₀ * (pdist e.1 0 : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have hc3 : μ / 2 * (pdist y 0 : ℝ) ≤ μ / 2 * ((pdist e.1 y : ℝ) + (pdist e.1 0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    have hc4 : μ / 2 * (pdist e.1 0 : ℝ) ≤ μ / 2 * ((pdist e.1 y : ℝ) + (pdist e.1 0 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (pdist e.1 y) : (0 : ℝ) ≤ _)])
        (by positivity)
    calc C * Real.exp (-(c * (pdist e.1 y : ℝ))) * (C₀ * Real.exp (-(c₀ * (pdist e.1 0 : ℝ))))
        = C * C₀ * Real.exp (-(c * (pdist e.1 y : ℝ)) + -(c₀ * (pdist e.1 0 : ℝ))) := by
          rw [Real.exp_add]; ring
      _ ≤ C * C₀ * Real.exp (-(μ / 2 * (pdist y 0 : ℝ)) + -(μ / 2 * (pdist e.1 0 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hC hC₀)
          nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  have hsum : Summable fun e : Link ℤ =>
      C * C₀ * Real.exp (-(μ / 2 * (pdist y 0 : ℝ))) * Real.exp (-(μ / 2 * (pdist e.1 0 : ℝ))) :=
    hS.mul_left _
  have hnorm : Summable fun e => ‖J e * g e‖ :=
    Summable.of_nonneg_of_le (fun e => norm_nonneg _) (fun e => by simpa using hpt e) hsum
  have hJg : Summable fun e => J e * g e := hnorm.of_norm
  refine ⟨hJg, ?_⟩
  calc |∑' e, J e * g e| = ‖∑' e, J e * g e‖ := rfl
    _ ≤ ∑' e, ‖J e * g e‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' e : Link ℤ, C * C₀ * Real.exp (-(μ / 2 * (pdist y 0 : ℝ))) *
          Real.exp (-(μ / 2 * (pdist e.1 0 : ℝ))) :=
        hnorm.tsum_le_tsum (fun e => by simpa using hpt e) hsum
    _ = _ := by rw [tsum_mul_left]; ring

end YMFlow.M1.Uniform
