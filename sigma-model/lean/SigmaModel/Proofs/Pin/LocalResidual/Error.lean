module

public import SigmaModel.Statements.Pin.Local
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! PinLocalError, L4388 and L4571. Hölder's inequality for the finite source sum. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem PinLocalError.proof : PinLocalError.Stmt := by
  intro Ω I _ _ n μ p ε hp _ r h hr hh hsum
  have hp' : 0 < p := by linarith
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ (2 * p)⁻¹) (by positivity),
      ← ENNReal.ofReal_inv_of_pos hp']
    congr 1
    field_simp
    norm_num⟩
  let g := fun S q => h S q • r S q
  have hg (S : I) : MemLp (g S) (ENNReal.ofReal p) μ := (hh S).smul (hr S)
  have hf : (fun q => ∑ S, h S q • r S q) = ∑ S, g S := by
    funext q
    simp [g, Finset.sum_apply]
  dsimp only
  rw [hf]
  change MemLp (∑ S, g S) (ENNReal.ofReal p) μ ∧
    eLpNorm (∑ S, g S) (ENNReal.ofReal p) μ ≤ ε * pinSup μ (2 * p) h
  refine ⟨memLp_finsetSum' Finset.univ (fun S _ => hg S), ?_⟩
  calc
    _ ≤ ∑ S, eLpNorm (g S) (ENNReal.ofReal p) μ :=
      eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ∑ S, eLpNorm (r S) (ENNReal.ofReal (2 * p)) μ * pinSup μ (2 * p) h := by
      apply Finset.sum_le_sum
      intro S _
      have hholder : eLpNorm (g S) (ENNReal.ofReal p) μ ≤
          eLpNorm (h S) (ENNReal.ofReal (2 * p)) μ *
            eLpNorm (r S) (ENNReal.ofReal (2 * p)) μ :=
        eLpNorm_smul_le_mul_eLpNorm (hh S).aestronglyMeasurable (hr S).aestronglyMeasurable
      refine hholder.trans ?_
      rw [mul_comm (eLpNorm (h S) _ _)]
      exact mul_le_mul_right (Finset.le_sup (f := fun x =>
        eLpNorm (h x) (ENNReal.ofReal (2 * p)) μ) (Finset.mem_univ S)) _
    _ = (∑ S, eLpNorm (r S) (ENNReal.ofReal (2 * p)) μ) * pinSup μ (2 * p) h :=
      (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_left hsum _

end SigmaModel
