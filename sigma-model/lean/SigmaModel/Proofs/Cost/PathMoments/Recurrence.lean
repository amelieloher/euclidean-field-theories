module

public import SigmaModel.Proofs.Cost.PathMoments.Tail
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Iteration of the truncated moment inequality (L5062–L5072)
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostPathMoments

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_cont {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Convert an Lp norm estimate for a nonnegative function to an integral estimate. -/
theorem integral_power_bound {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    {f : Ω → ℝ} (hf : Continuous f) (hf' : ∀ q, 0 ≤ f q)
    (h : eLpNorm f (ENNReal.ofReal m) μ ≤ ENNReal.ofReal K) :
    (∫ q, f q ^ m ∂μ) ≤ K ^ m := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hm) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hm.le, one_div] at h
  have hh := (ENNReal.rpow_inv_le_iff hm).mp h
  simp_rw [Real.enorm_eq_ofReal (hf' _), ENNReal.ofReal_rpow_of_nonneg (hf' _) hm.le] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_cont (μ := μ) (hf.rpow_const fun _ => Or.inr hm.le))
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf' x) _),
    ENNReal.ofReal_rpow_of_nonneg hK hm.le] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hK _)).mp hh

/-- Truncation bounds the integrated error by a summable relative loss and a
summable absolute loss. -/
theorem integrated_error {p b C : ℝ} (hp : 0 ≤ p) (hb : 1 ≤ b) (hC : 0 ≤ C)
    {f d : Ω → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hf₁ : ∀ ω, f ω ≤ b ^ (p / 2))
    (hd₀ : ∀ ω, 0 ≤ d ω)
    (h : eLpNorm d (ENNReal.ofReal (3 * p + 3)) μ ≤
      ENNReal.ofReal (C * b ^ (-(2 / 3 : ℝ)))) :
    (∫ ω, f ω * (1 + d ω) ∂μ) ≤
      (1 + b ^ (-(1 / 2 : ℝ))) * (∫ ω, f ω ∂μ) + C ^ (3 * p + 3) * b⁻¹ := by
  have hdp := hd.rpow_const (fun _ => Or.inr (show 0 ≤ 3 * p + 3 by linarith))
  have hbound := integral_power_bound (μ := μ) (show 0 < 3 * p + 3 by linarith)
    (by positivity) hd hd₀ h
  calc
    _ ≤ ∫ ω, (1 + b ^ (-(1 / 2 : ℝ))) * f ω +
        b ^ (p / 2 + (3 * p + 2) / 2) * d ω ^ (3 * p + 3) ∂μ := by
      apply integral_mono (integrable_cont (hf.mul (continuous_const.add hd)))
        (integrable_cont ((continuous_const.mul hf).add (continuous_const.mul hdp)))
      intro ω
      change f ω * (1 + d ω) ≤ (1 + b ^ (-(1 / 2 : ℝ))) * f ω +
        b ^ (p / 2 + (3 * p + 2) / 2) * d ω ^ (3 * p + 3)
      have hh := weighted_error hp hb (hf₀ ω) (hf₁ ω) (hd₀ ω)
      linarith only [hh, show f ω * (1 + d ω) = f ω + f ω * d ω by ring,
        show (1 + b ^ (-(1 / 2 : ℝ))) * f ω = f ω + b ^ (-(1 / 2 : ℝ)) * f ω by ring]
    _ = (1 + b ^ (-(1 / 2 : ℝ))) * (∫ ω, f ω ∂μ) +
        b ^ (p / 2 + (3 * p + 2) / 2) * ∫ ω, d ω ^ (3 * p + 3) ∂μ := by
      rw [integral_add ((integrable_cont hf).const_mul _)
        ((integrable_cont hdp).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      rw [← tail_budget (p := p) hb hC]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hbound (by positivity)) _

/-- A recurrence with summable relative errors and additive errors remains bounded. -/
theorem recurrence_bound (N : ℕ) (M e : ℕ → ℝ) (K S : ℝ)
    (hK : 0 ≤ K) (he : ∀ i < N, 0 ≤ e i) (hM : M 0 ≤ 1)
    (hstep : ∀ i < N, M (i + 1) ≤ (1 + e i) * M i + K * e i)
    (hs : ∑ i ∈ Finset.range N, e i ≤ S) :
    ∀ i ≤ N, M i ≤ (1 + K) * Real.exp S := by
  have hrec (i : ℕ) (hi : i ≤ N) :
      M i + K ≤ (1 + K) * Real.exp (∑ j ∈ Finset.range i, e j) := by
    induction i with
    | zero => simpa using add_le_add_left hM K
    | succ i ih =>
      have hi' : i < N := by omega
      calc
        _ ≤ (1 + e i) * (M i + K) := by
          have hh := hstep i hi'
          linarith only [hh, show (1 + e i) * (M i + K) =
            (1 + e i) * M i + K * e i + K by ring]
        _ ≤ (1 + e i) * ((1 + K) * Real.exp (∑ j ∈ Finset.range i, e j)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith [he i hi'])
        _ ≤ Real.exp (e i) * ((1 + K) * Real.exp (∑ j ∈ Finset.range i, e j)) :=
          mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (e i))
            (by positivity)
        _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring
  intro i hi
  have hsum : (∑ j ∈ Finset.range i, e j) ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun j hj _ => he j (Finset.mem_range.mp hj))).trans hs
  exact (le_add_of_nonneg_right hK).trans ((hrec i hi).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity)))

end SigmaModel.CostPathMoments
