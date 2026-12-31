module

public import SigmaModel.Statements.FieldLimit.Strong
public import SigmaModel.Proofs.FieldLimit.Resolvent.InnerHolder

/-! # FieldStrongBracket (L8165–L8168) -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem FieldStrongBracket.proof : FieldStrongBracket.Stmt := by
  intro Ω _ μ ι _ F F' G G' hF hF' hG hG'
  let a := fun q => inner ℝ ((F - F') q) (G q)
  let b := fun q => inner ℝ (F' q) ((G - G') q)
  have he : (fun q => inner ℝ (F q) (G q) - inner ℝ (F' q) (G' q)) = a + b := by
    funext q
    simp only [a, b, Pi.add_apply, Pi.sub_apply, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  exact (eLpNorm_add_le le_rfl).trans
    (add_le_add
      (FieldResolvent.eLpNorm_inner_le (𝕜 := ℝ) (hF.sub hF').aestronglyMeasurable
        hG.aestronglyMeasurable)
      (FieldResolvent.eLpNorm_inner_le (𝕜 := ℝ) hF'.aestronglyMeasurable
        (hG.sub hG').aestronglyMeasurable))

end SigmaModel
