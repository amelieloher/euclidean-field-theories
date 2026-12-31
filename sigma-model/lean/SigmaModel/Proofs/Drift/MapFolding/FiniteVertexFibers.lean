module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Grouping lifted vertices on a fixed finite quotient

L2238 and L2435. A countable coefficient family projects to finitely many
labelled vertices. Grouping by this projection permits finite differentiation
before expanding the products of the folded coefficients.
-/

public section

namespace SigmaModel.DriftMapFold

theorem sum_projected_coefficients {A B : Type*} [Fintype B] (proj : A → B)
    (c : A → ℝ) (hc : Summable fun a => |c a|) (w : B → ℝ) :
    (∑ b, (∑' a : proj ⁻¹' ({b} : Set B), c a.val) * w b) =
      ∑' a, c a * w (proj a) := by
  classical
  let M := ∑ b, |w b|
  have hb (b : B) : |w b| ≤ M :=
    Finset.single_le_sum (f := fun b => |w b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have hs : Summable fun a => c a * w (proj a) := by
    refine (hc.mul_right M).of_norm_bounded fun a => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  rw [← (hs.hasSum.tsum_fiberwise proj).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun a => ?_
  have ha : proj a.val = b := a.property
  rw [ha]

theorem sum_projected_coefficient_pairs {A B X Y : Type*} [Fintype X] [Fintype Y]
    (p : A → X) (q : B → Y) (c : A → ℝ) (d : B → ℝ)
    (hc : Summable fun a => |c a|) (hd : Summable fun b => |d b|) (w : X → Y → ℝ) :
    (∑ x, ∑ y, ((∑' a : p ⁻¹' ({x} : Set X), c a.val) *
      (∑' b : q ⁻¹' ({y} : Set Y), d b.val)) * w x y) =
      ∑' a, ∑' b, (c a * d b) * w (p a) (q b) := by
  classical
  let C (x : X) := ∑' a : p ⁻¹' ({x} : Set X), c a.val
  let D (y : Y) := ∑' b : q ⁻¹' ({y} : Set Y), d b.val
  change (∑ x, ∑ y, (C x * D y) * w x y) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_projected_coefficients p c hc (fun x => ∑ y, D y * w x y)]
  refine tsum_congr fun a => ?_
  rw [sum_projected_coefficients q d hd (w (p a)), ← tsum_mul_left]

end SigmaModel.DriftMapFold
