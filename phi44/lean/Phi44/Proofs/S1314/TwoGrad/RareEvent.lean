module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar rare-event bound for Step 2

The tail of a component of the test is controlled by its squared norm,
and replacing it by a truncated component only pairs against the
other gradient on that tail, as in lines 5260–5262.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Chebyshev in the squared norm used for the clipping event. -/
public theorem measure_clip_event_le {v : X → ℂ} (hv : MemLp v 2 μ) {a : ℝ} (ha : 0 < a) :
    μ {x | a < ‖v x‖} ≤ (∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (a ^ 2) := by
  apply (measure_mono (t := {x | ENNReal.ofReal (a ^ 2) ≤ ‖v x‖ₑ ^ 2}) ?_).trans
    (meas_ge_le_lintegral_div (hv.aestronglyMeasurable.aemeasurable.enorm.pow_const (2 : ℕ))
      (by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using pow_pos ha 2) ENNReal.ofReal_ne_top)
  intro x hx
  change ENNReal.ofReal (a ^ 2) ≤ ‖v x‖ₑ ^ 2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hx.le 2)

/-- A bound for the difference between the original and the clipped
pairing, using the restricted second moment of the other factor. -/
public theorem clip_pairing_le {v v' w : X → ℂ}
    (hv : MemLp v 2 μ) (hv' : MemLp v' 2 μ) (hw : MemLp w 2 μ)
    (E : Set X) (hE : MeasurableSet E)
    (hs : ∀ᵐ x ∂μ, x ∉ E → v x = v' x)
    (hb : ∀ᵐ x ∂μ, ‖v x - v' x‖ ≤ ‖v x‖) :
    ‖∫ x, conj (v x - v' x) * w x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) * Real.sqrt (∫ x in E, ‖w x‖ ^ 2 ∂μ) := by
  have he : (∫ x, conj (v x - v' x) * w x ∂μ) =
      ∫ x in E, conj (v x - v' x) * w x ∂μ := by
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    by_cases h : x ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, hx h]
  rw [he]
  have hL : Integrable (fun x => ‖v x - v' x‖ * ‖w x‖) (μ.restrict E) :=
    (((hv.sub hv').restrict E).norm).integrable_mul ((hw.restrict E).norm)
  have hR : Integrable (fun x => ‖v x‖ * ‖w x‖) (μ.restrict E) :=
    (hv.restrict E).norm.integrable_mul (hw.restrict E).norm
  have hb' : ∀ᵐ x ∂μ.restrict E, ‖v x - v' x‖ * ‖w x‖ ≤ ‖v x‖ * ‖w x‖ :=
    ae_restrict_of_ae (hb.mono fun _ hx => mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict E)
    (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    (by simpa using hv.restrict E : MemLp v (ENNReal.ofReal 2) (μ.restrict E))
    (by simpa using hw.restrict E : MemLp w (ENNReal.ofReal 2) (μ.restrict E))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  calc
    _ ≤ ∫ x in E, ‖v x - v' x‖ * ‖w x‖ ∂μ := by
      simpa only [norm_mul, Complex.norm_conj] using
        norm_integral_le_integral_norm (μ := μ.restrict E) (fun x => conj (v x - v' x) * w x)
    _ ≤ ∫ x in E, ‖v x‖ * ‖w x‖ ∂μ := integral_mono_ae hL hR hb'
    _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => sq_nonneg _) (hv.norm.integrable_sq))) (Real.sqrt_nonneg _))

end Phi44.Proofs.TwoGrad
