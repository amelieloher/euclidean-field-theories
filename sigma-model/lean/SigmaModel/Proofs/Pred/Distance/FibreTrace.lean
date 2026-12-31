module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Basic.Real.Basic

/-! Absolute sums and products over fibres, for P2:L3276–3281. -/

public section

namespace SigmaModel.Pred.Distance

theorem fibre_abs_bound {X Y : Type*} (p : X → Y) (f : X → ℝ)
    (hf : Summable (fun x => |f x|)) (y : Y) :
    |∑' z : {x // p x = y}, f z.val| ≤ ∑' x, |f x| := by
  have hs := hf.subtype (fun x => p x = y)
  calc
    _ ≤ ∑' z : {x // p x = y}, |f z.val| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun z : {x // p x = y} => f z.val)
          (by simpa only [Real.norm_eq_abs, Function.comp_def] using hs)
    _ ≤ _ := Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hs hf

theorem fibre_trace {X Y : Type*} [Fintype Y] (p : X → Y) (f g : X → ℝ)
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    let F := fun y => ∑' z : {x // p x = y}, f z.val
    let G := fun y => ∑' z : {x // p x = y}, g z.val
    Summable (fun x => f x * G (p x)) ∧
      (∑ y, F y * G y) = ∑' x, f x * G (p x) := by
  dsimp only
  let G := fun y => ∑' z : {x // p x = y}, g z.val
  have hs : Summable (fun x => |f x * G (p x)|) := by
    apply (hf.mul_right (∑' x, |g x|)).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fibre_abs_bound p g hg _) (abs_nonneg _)
  refine ⟨hs.of_abs, ?_⟩
  have h := hs.of_abs.hasSum.tsum_fiberwise p
  rw [← h.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun z => ?_
  rw [z.property]

end SigmaModel.Pred.Distance
