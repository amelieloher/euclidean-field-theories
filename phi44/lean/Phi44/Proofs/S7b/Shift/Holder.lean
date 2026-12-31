module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Hölder's inequality for two transfer factors and one growth factor
in the old difference (paper line 1626). -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem shift_holder_442 : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

/-- Integrability and the quantitative bound for one summand of the old
difference once the variation envelope has been expanded. -/
theorem shift_old_holder {f g h : X → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hh : MemLp h 2 μ) :
    Integrable (fun z => f z * g z * h z) μ ∧
      (∫ z, |f z * g z * h z| ∂μ) ≤ lpNorm f 4 μ * lpNorm g 4 μ * lpNorm h 2 μ := by
  let := shift_holder_442
  have hfg : MemLp (f * g) 2 μ := hf.mul hg
  have hi : MemLp ((f * g) * h) 1 μ := hfg.mul hh
  have h₁ : eLpNorm (f * g) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h₂ : eLpNorm ((f * g) * h) 1 μ ≤ eLpNorm (f * g) 2 μ * eLpNorm h 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm hfg.aestronglyMeasurable hh.aestronglyMeasurable
  have hfin : eLpNorm f 4 μ * eLpNorm g 4 μ * eLpNorm h 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin (h₂.trans (mul_le_mul_left h₁ _))
  simp only [ENNReal.toReal_mul, toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,
    Pi.mul_apply, Real.norm_eq_abs] at hreal
  exact ⟨memLp_one_iff_integrable.mp hi, hreal⟩

end Phi44.Proofs
