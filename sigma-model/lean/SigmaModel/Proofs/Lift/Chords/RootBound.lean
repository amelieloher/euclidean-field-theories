module

public import SigmaModel.Proofs.Lift.Chords.WeightedNorm
public import SigmaModel.Proofs.Lift.Chords.Scales

/-! The fixed-order chord consequence, taking the p-th root as in L4276–L4279. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

theorem chord_norm_from_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p C c b b' : ℝ} (hp : 1 ≤ p) (hC : 0 < C) (hc : 0 < c)
    (hs : 0 ≤ Real.log b) (hlog : 1 / 2 * Real.log b ≤ Real.log b')
    {f Y : Ω → ℝ} (hf : Measurable f) (hY : Measurable Y)
    (hf₂ : MemLp f (ENNReal.ofReal (2 * p)) μ)
    (h : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal |Y x| ^ (2 * p) ∂μ) ≤
      ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) +
        ENNReal.ofReal (C * Real.exp (-c * Real.log b' ^ 5)) *
          eLpNorm (fun x => |f x| ^ p) 2 μ) :
    let A := max 1 (C ^ p⁻¹)
    eLpNorm (fun x => Y x ^ 2 * f x) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ +
      ENNReal.ofReal (A * Real.exp (-(c / (32 * p)) * Real.log b ^ 5)) *
        eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
  intro A
  have hE : (C * Real.exp (-c * Real.log b' ^ 5)) ^ p⁻¹ ≤
      A * Real.exp (-(c / (32 * p)) * Real.log b ^ 5) := by
    calc
      _ ≤ (C * Real.exp (-(c / 32) * Real.log b ^ 5)) ^ p⁻¹ :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (chord_error_compare hc.le hs hlog) hC.le)
          (by positivity)
      _ = C ^ p⁻¹ * Real.exp (-(c / (32 * p)) * Real.log b ^ 5) := by
        rw [Real.mul_rpow hC.le (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _),
          Real.log_exp]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  refine (squared_product_bound hp hC.le (by positivity) hf hY hf₂ h).trans ?_
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hE) _)

end SigmaModel.LiftChordProof
