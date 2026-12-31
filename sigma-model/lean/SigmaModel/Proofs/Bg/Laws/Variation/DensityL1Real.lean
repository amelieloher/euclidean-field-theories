module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# L¹ error of real densities

`DensityL1Real` identifies the L¹ error of the real densities at L7297–L7303.


-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

theorem DensityL1Real.proof : DensityL1Real.Stmt := by
  intro X _ base f g hf hg f0 g0
  have hi : Integrable (fun x => |f x - g x|) base := (hf.sub hg).abs
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => abs_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_sub _ (g0 x), ← ENNReal.ofReal_sub _ (f0 x)]
  rcases le_total (f x) (g x) with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]

end SigmaModel.Bg
