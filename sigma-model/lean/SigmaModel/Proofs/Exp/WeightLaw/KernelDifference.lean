module

public import SigmaModel.Defs.Obs.Torus
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Parameter differences under periodization and a common cutoff (L7073). -/

public section

namespace SigmaModel.WeightLaw

/-- The absolute mass of a difference row bounds the difference at every folded entry.
The individual rows must converge so that subtraction commutes with the fold. -/
theorem fold_difference_le {X Y X' Y' : Type*} (lift : X' → X) (proj : Y → Y')
    (A B : X → Y → ℝ) (x : X') (y : Y') {t : ℝ}
    (hA : Summable (fun z => ‖A (lift x) z‖))
    (hB : Summable (fun z => ‖B (lift x) z‖))
    (h : (∑' z, ‖A (lift x) z - B (lift x) z‖) ≤ t) :
    ‖foldKernel lift proj A x y - foldKernel lift proj B x y‖ ≤ t := by
  let f := fun z => A (lift x) z - B (lift x) z
  have hs : Summable (fun z => ‖f z‖) :=
    (hA.add hB).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_sub_le _ _)
  have hsa : Summable (fun z : {z // proj z = y} => A (lift x) z) :=
    hA.of_norm.subtype _
  have hsb : Summable (fun z : {z // proj z = y} => B (lift x) z) :=
    hB.of_norm.subtype _
  unfold foldKernel
  rw [← hsa.tsum_sub hsb]
  exact (norm_tsum_le_tsum_norm (hs.subtype _)).trans
    ((Summable.tsum_subtype_le (fun z => ‖f z‖) {z | proj z = y}
      (fun z => norm_nonneg (f z)) hs).trans h)

/-- A common geometric restriction cannot enlarge the absolute mass of a difference row. -/
theorem restricted_difference_le {Y : Type*} (P : Y → Prop) [DecidablePred P]
    (A B : Y → ℝ) {t : ℝ} (hA : Summable (fun z => ‖A z‖))
    (hB : Summable (fun z => ‖B z‖)) (h : (∑' z, ‖A z - B z‖) ≤ t) :
    (∑' z, ‖(if P z then A z else 0) - (if P z then B z else 0)‖) ≤ t := by
  have hs : Summable (fun z => ‖A z - B z‖) :=
    (hA.add hB).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_sub_le _ _)
  have hl (z : Y) :
      ‖(if P z then A z else 0) - (if P z then B z else 0)‖ ≤ ‖A z - B z‖ := by
    split <;> simp_all
  have hr := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hl
  exact (hr.tsum_le_tsum hl hs).trans h

end SigmaModel.WeightLaw
