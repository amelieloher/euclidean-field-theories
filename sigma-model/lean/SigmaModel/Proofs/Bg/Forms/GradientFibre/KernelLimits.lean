module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional square-integrable limits

Summable squared errors pass to almost every conditional law (L239–L246,
L5633–L5645, L7400–L7407).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {m : Measure X} (K : Kernel X Y)

/-- A square-integrable measurable field remains square integrable on almost every fibre. -/
theorem ae_memLp_two_kernel {f : Y → E} (hf : Measurable f)
    (h : MemLp f 2 (K ∘ₘ m)) : ∀ᵐ x ∂m, MemLp f 2 (K x) := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi] with x hx
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hx

/-- Summable squared integral errors converge to zero in the fibre (L^2) seminorm a.e. -/
theorem ae_tendsto_eLpNorm_kernel_of_summable_sq
    (f : ℕ → Y → E) (hf : ∀ k, Measurable (f k))
    (hi : ∀ k, MemLp (f k) 2 (K ∘ₘ m))
    (hs : Summable fun k => ∫ y, ‖f k y‖ ^ 2 ∂(K ∘ₘ m)) :
    ∀ᵐ x ∂m, Tendsto (fun k => eLpNorm (f k) 2 (K x)) atTop (𝓝 0) := by
  let H (k : ℕ) (x : X) := ∫⁻ y, ENNReal.ofReal (‖f k y‖ ^ 2) ∂K x
  have hm (k : ℕ) : Measurable (H k) :=
    ((hf k).norm.pow_const 2).ennreal_ofReal.lintegral_kernel
  have hsum : (∫⁻ x, ∑' k, H k x ∂m) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    have he (k : ℕ) : (∫⁻ x, H k x ∂m) =
        ENNReal.ofReal (∫ y, ‖f k y‖ ^ 2 ∂(K ∘ₘ m)) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (hi k).aestronglyMeasurable).1 (hi k))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact (Measure.lintegral_bind K.aemeasurable
        ((hf k).norm.pow_const 2).ennreal_ofReal.aemeasurable).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hsum] with x hx
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have he (k : ℕ) : eLpNorm (f k) 2 (K x) = H k x ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (hf k).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    apply lintegral_congr
    intro y
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he]
  have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp ht
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    using hc

end SigmaModel
