module

public import SigmaModel.Statements.Exp.Product
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute expansion of kinetic squares (L1463–L1466)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical

private theorem prod_summable {ι : Type*} (a : ι → ℝ)
    (ha : Summable a) (hpos : ∀ i, 0 ≤ a i) :
    Summable (fun p : ι × ι => a p.1 * a p.2) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (hpos p.1) (hpos p.2))).2
  refine ⟨fun i => ha.mul_left (a i), ?_⟩
  simp only [tsum_mul_left]
  exact ha.mul_right _

theorem inner_pair_summable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hv : Summable (fun i => ‖v i‖)) :
    Summable (fun p : ι × ι => ‖inner ℝ (v p.1) (v p.2)‖) :=
  (prod_summable _ hv (fun _ => norm_nonneg _)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_inner_le_norm _ _)

theorem square_tsum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ι → E) (hv : Summable (fun i => ‖v i‖)) :
    ‖∑' i, v i‖ ^ 2 = ∑' p : ι × ι, inner ℝ (v p.1) (v p.2) := by
  rw [(inner_pair_summable v hv).of_norm.tsum_prod, ← real_inner_self_eq_norm_sq]
  change (innerSL ℝ (∑' i, v i)) (∑' i, v i) = _
  rw [(innerSL ℝ (∑' i, v i)).map_tsum hv.of_norm]
  apply tsum_congr
  intro i
  rw [show (innerSL ℝ (∑' j, v j)) (v i) = (innerSL ℝ (v i)) (∑' j, v j) from
    real_inner_comm _ _, (innerSL ℝ (v i)).map_tsum hv.of_norm]
  rfl

theorem square_tail {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ι → E) (hv : Summable (fun i => ‖v i‖)) (keep : ι → Prop) :
    ‖∑' i, v i‖ ^ 2 - ‖∑' i, if keep i then v i else 0‖ ^ 2 =
      ∑' p : ι × ι, if keep p.1 ∧ keep p.2 then 0 else inner ℝ (v p.1) (v p.2) := by
  let w := fun i => if keep i then v i else 0
  have hw : Summable (fun i => ‖w i‖) := hv.of_nonneg_of_le (fun _ => norm_nonneg _) (by
    intro i
    dsimp [w]
    split_ifs <;> simp)
  rw [square_tsum v hv, square_tsum w hw, ←
    (inner_pair_summable v hv).of_norm.tsum_sub (inner_pair_summable w hw).of_norm]
  apply tsum_congr
  intro p
  dsimp [w]
  by_cases h₁ : keep p.1 <;> by_cases h₂ : keep p.2 <;> simp [h₁, h₂]

end SigmaModel.KineticExponentIdentity
