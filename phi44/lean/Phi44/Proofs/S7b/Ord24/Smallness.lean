module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Thresholds for the outgoing derivative coefficients

These are the two scalar choices in paper lines 1536–1538:
large block width before small energy size.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Ord24

/-- A positive threshold gives an eventual upper bound in the
right-hand neighbourhood of zero. -/
public theorem nearLe {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ hv => hv.le

/-- A strict inequality at zero holds uniformly below a sufficiently
small nonnegative cutoff. -/
public theorem belowCutoff {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f 0) (ha : f 0 < a) :
    ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ ε ∈ Icc 0 ε₀, f ε ≤ a := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (hf.preimage_mem_nhds (Iio_mem_nhds ha))
  filter_upwards [nearLe (half_pos hr)] with ε₀ hε₀
  intro ε hε
  apply (h ?_).le
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
  exact (hε.2.trans hε₀).trans_lt (half_lt_self hr)

/-- Both column gains are eventually small as the block width grows. -/
public theorem largeBlockGains {ζ C D : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ b : ℕ in atTop,
      C * (b : ℝ) ^ (-2 * ζ) ≤ 1 / 4 ∧ D * ((b : ℝ) ^ (-ζ)) ^ 2 ≤ 1 / 4 := by
  have ht (s : ℝ) (hs : s < 0) :
      Tendsto (fun b : ℕ => (b : ℝ) ^ s) atTop (𝓝 0) :=
    by simpa only [neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun b : ℕ => C * (b : ℝ) ^ (-2 * ζ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ht _ (by linarith)).const_mul C
  have hD : Tendsto (fun b : ℕ => D * ((b : ℝ) ^ (-ζ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      ((ht _ (neg_neg_of_pos hζ)).pow 2).const_mul D
  exact (hC.eventually (Iic_mem_nhds (by norm_num))).and (hD.eventually (Iic_mem_nhds (by norm_num)))

end Phi44.Proofs.Ord24
