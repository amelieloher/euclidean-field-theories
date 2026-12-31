module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The triangle bounds for the weighted prediction tests in L5007 and L5018. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostAngleChord

/-- A finite extended-norm estimate supplies the real norm estimate and membership. -/
theorem lp_of_eLp_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} {f : Ω → E} {C : ℝ}
    (_hf : StronglyMeasurable f) (hC : 0 ≤ C)
    (h : eLpNorm f p μ ≤ ENNReal.ofReal C) :
    MemLp f p μ ∧ lpNorm f p μ ≤ C := by
  have hm : MemLp f p μ := memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hm, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_lpNorm hm]
  exact h

/-- Compare adjacent weighted tests via their respective central spins. -/
theorem weighted_difference_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f f' u u' : Ω → E) (z z' : ℝ)
    (hf : MemLp f p μ) (_hf' : MemLp f' p μ)
    (hu : MemLp u p μ) (hu' : MemLp u' p μ) :
    lpNorm (z • f - z' • f') p μ ≤
      |z| * lpNorm (f - u) p μ + |z| * lpNorm (u - u') p μ +
      |z - z'| * lpNorm u' p μ + |z'| * lpNorm (f' - u') p μ := by
  have he : z • f - z' • f' =
      ((z • (f - u) + z • (u - u')) + (z - z') • u') - z' • (f' - u') := by
    module
  rw [he]
  have h₁ := ((hf.sub hu).const_smul z).add ((hu.sub hu').const_smul z)
  have h₂ := h₁.add (hu'.const_smul (z - z'))
  refine (lpNorm_sub_le h₂ hp).trans ?_
  refine add_le_add ?_
    (by simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, le_refl])
  refine (lpNorm_add_le h₁ hp).trans ?_
  refine add_le_add ?_
    (by simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, le_refl])
  exact (lpNorm_add_le ((hf.sub hu).const_smul z) hp).trans (by
    simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, le_refl])

end SigmaModel.CostAngleChord
