module

public import Phi44.Proofs.S12.Average.Locality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locality induction for the response Hessians

The two estimates at paper lines 4246–4250 use the small contribution
from the preceding response scale, and then compare the two tails
of the increment.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

/-- The factor propagated from a smaller response length is eventually
less than any prescribed positive threshold. -/
public theorem eventually_tail_absorb (c C κ : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop,
      4 * (C * Real.exp (-c * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (2 + 2 * κ) ≤ 1 := by
  let a := 4 * C ^ 2 * Real.exp (2 * c)
  have he (b : ℕ) :
      4 * (C * Real.exp (-c * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (2 + 2 * κ) =
        a * ((b : ℝ) ^ (2 + 2 * κ) * Real.exp (-(2 * c) * b)) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, show
      -c * ((b : ℝ) - 1) + -c * ((b : ℝ) - 1) = 2 * c + -(2 * c) * b by ring, Real.exp_add]
    dsimp only [a]
    ring
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + 2 * κ) (2 * c)
    (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul a
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (Iio_mem_nhds zero_lt_one)] with b hb
  rw [he]
  exact le_of_lt hb

/-- The sum estimate for tails also applies to the increment, with the
same factor two as for the sum of two responses. -/
public theorem farNormSq_sub_le {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {U V : TorusField N → TorusSite N → TorusSite N → ℂ}
    (hU : ∀ x y, MemLp (fun φ => U φ x y) 2 μ)
    (hV : ∀ x y, MemLp (fun φ => V φ x y) 2 μ) (d : ℝ) :
    farNormSq μ (fun φ x y => U φ x y - V φ x y) d ≤
      2 * (farNormSq μ U d + farNormSq μ V d) := by
  have hn : farNormSq μ (fun φ x y => -V φ x y) d = farNormSq μ V d := by
    simp only [farNormSq, enorm_neg]
  have hh := farNormSq_add_le (V := fun φ x y => -V φ x y) hU (fun x y => (hV x y).neg) d
  rwa [hn, ← show (fun φ x y => U φ x y - V φ x y) =
    (fun φ x y => U φ x y + -V φ x y) by rfl] at hh

/-- A scaled exponential tail for the difference between adjacent
responses. The input tails are those at the two own-scale cutoffs. -/
public theorem adjacent_increment_tail {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {U V : TorusField N → TorusSite N → TorusSite N → ℂ}
    (hU : ∀ x y, MemLp (fun φ => U φ x y) 2 μ)
    (hV : ∀ x y, MemLp (fun φ => V φ x y) 2 μ)
    {r R c C : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hc : 0 ≤ c) (hC : 0 ≤ C) {τ : ℝ} (hτ : 1 ≤ τ)
    (hDU : ∀ d' : ℝ, 0 ≤ d' → farNormSq μ U (R + d') ≤
      ENNReal.ofReal ((C * Real.exp (-c * d' / R)) ^ 2) * farNormSq μ U R)
    (hDV : ∀ d' : ℝ, 0 ≤ d' → farNormSq μ V (r + d') ≤
      ENNReal.ofReal ((C * Real.exp (-c * d' / r)) ^ 2) * farNormSq μ V r) :
    farNormSq μ (fun φ x y => U φ x y - V φ x y) (τ * R) ≤
      2 * (ENNReal.ofReal ((C * Real.exp (-c * (τ - 1))) ^ 2) *
        (farNormSq μ U R + farNormSq μ V r)) := by
  have hR := hr.trans_le hrR
  have hτR : R ≤ τ * R := by nlinarith only [mul_nonneg (sub_nonneg.mpr hτ) hR.le]
  have hτr : r ≤ τ * R := hrR.trans hτR
  have hhU := hDU (τ * R - R) (sub_nonneg.mpr hτR)
  have hhV := hDV (τ * R - r) (sub_nonneg.mpr hτr)
  rw [add_sub_cancel, show -c * (τ * R - R) / R = -c * (τ - 1) by field_simp [hR.ne']] at hhU
  rw [add_sub_cancel] at hhV
  have hex : -c * (τ * R - r) / r ≤ -c * (τ - 1) := by
    apply (div_le_iff₀ hr).mpr
    have hh := mul_nonneg (mul_nonneg hc (zero_le_one.trans hτ)) (sub_nonneg.mpr hrR)
    nlinarith only [hh]
  have hL : ENNReal.ofReal ((C * Real.exp (-c * (τ * R - r) / r)) ^ 2) ≤
      ENNReal.ofReal ((C * Real.exp (-c * (τ - 1))) ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) hC) 2)
  exact (farNormSq_sub_le hU hV _).trans
    ((mul_le_mul' le_rfl (add_le_add hhU (hhV.trans (mul_le_mul' hL le_rfl)))).trans_eq (by simp only [mul_add]))

end Phi44.Proofs.Average
