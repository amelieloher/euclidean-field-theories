module

public import KPZ.Defs.Disk
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by a bounded weight

An essentially bounded weight acts continuously on square-integrable
functions on the disk.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Multiplication by a bounded weight is continuous on the disk L². -/
theorem continuous_weight_smul (W : Lp ℝ ⊤ diskVolume) :
    Continuous (fun f : Lp ℝ 2 diskVolume => (W • f : Lp ℝ 2 diskVolume)) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖W‖₊) fun x y => ?_).continuous
  have he : (W • x : Lp ℝ 2 diskVolume) - W • y = W • (x - y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]
  rw [dist_eq_norm, dist_eq_norm, he]
  exact Lp.norm_smul_le W (x - y)

end KPZ
