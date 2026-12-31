module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Interchanging finite and absolutely convergent vertex sums

L2435–L2438. Every expression that depends only on projected labels
has finite range on the fixed quotient, so the lifted coefficients
control all rearrangements.
-/

public section

namespace SigmaModel.DriftMapFold

theorem finite_projection_summable {A B : Type*} [Fintype B]
    (p : A → B) {c : A → ℝ} (hc : Summable fun a => |c a|) (f : B → ℝ) :
    Summable (fun a => c a * f (p a)) := by
  let M := ∑ b, |f b|
  have h (b : B) : |f b| ≤ M :=
    Finset.single_le_sum (f := fun b => |f b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  refine (hc.mul_right M).of_norm_bounded fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem finite_vertex_sums_comm {A B E : Type*} [Fintype B] [Fintype E]
    (p : A → B) (c : A → ℝ) (hc : Summable fun a => |c a|) (F : E → B → ℝ) :
    (∑' a, c a * ∑ e, F e (p a)) = ∑ e, ∑' a, c a * F e (p a) := by
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun e _ => finite_projection_summable p hc (F e))

theorem finite_sum_vertex_pairs_comm {A B X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (p : A → X) (q : B → Y) (c : A → ℝ) (b : B → ℝ)
    (hc : Summable fun a => |c a|) (hb : Summable fun x => |b x|) (F : E → X → Y → ℝ) :
    (∑' a, ∑' x, (c a * b x) * ∑ e, F e (p a) (q x)) =
      ∑ e, ∑' a, ∑' x, (c a * b x) * F e (p a) (q x) := by
  let C (z : A × B) := c z.1 * b z.2
  let Q (z : A × B) := (p z.1, q z.2)
  have hC : Summable (fun z => |C z|) := by
    simp only [C, abs_mul]
    exact hc.mul_of_nonneg hb (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hh : Summable (fun z : A × B => C z * ∑ e, F e (Q z).1 (Q z).2) :=
    finite_projection_summable Q hC (fun y => ∑ e, F e y.1 y.2)
  rw [← hh.tsum_prod]
  rw [finite_vertex_sums_comm Q C hC (fun e y => F e y.1 y.2)]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (finite_projection_summable Q hC (fun y => F e y.1 y.2)).tsum_prod

end SigmaModel.DriftMapFold
