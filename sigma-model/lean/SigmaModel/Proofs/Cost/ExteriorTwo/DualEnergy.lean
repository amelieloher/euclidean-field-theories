module

public import SigmaModel.Defs.FormCalc.Products
import Mathlib.Tactic.Positivity

/-! Passing a graph test bound to its extended joint energy (L4840 and L4860). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

open FormCalc

/-- A graph norm bound that holds for every graph pair bounds the energy infimum. -/
theorem le_mul_hodgeEnergy {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} (sp : ι → ℝ) (P : FormSp 𝕜 ν (p + 1))
    (hP : hodgeEnergy sp P ≠ ⊤) {A C : ℝ} (hC : 0 ≤ C)
    (h : ∀ T ∈ hodgeGraph 𝕜 ν sp p, T.fst = P → A ≤ C * ‖T‖ ^ 2) :
    ENNReal.ofReal A ≤ ENNReal.ofReal C * hodgeEnergy sp P := by
  by_cases hz : C = 0
  · have hlt : hodgeEnergy sp P < ⊤ := lt_top_iff_ne_top.mpr hP
    obtain ⟨T, hT⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hTG, hT⟩ := iInf_lt_iff.mp hT
    obtain ⟨hTP, -⟩ := iInf_lt_iff.mp hT
    simpa [hz] using ENNReal.ofReal_le_ofReal (h T hTG hTP)
  · unfold hodgeEnergy
    have hc : ENNReal.ofReal C ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hC (Ne.symm hz))).ne'
    simp_rw [ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
    refine le_iInf fun T => le_iInf fun hT => le_iInf fun hTP => ?_
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h T hT hTP)

end SigmaModel.CostExteriorTwo
