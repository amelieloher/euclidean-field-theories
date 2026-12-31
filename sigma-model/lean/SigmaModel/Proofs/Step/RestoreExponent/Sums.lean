module

public import SigmaModel.Defs.Step.Restore
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Absolute regrouping of restoration sums (L2114–L2137). -/

public section

namespace SigmaModel

open Classical

/-- Summing one fibre by an indicator gives the same sum as summing over its subtype. -/
theorem tsum_indicator_fiber {A B E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (k : A → B) (f : A → E) (b : B) :
    (∑' a, if k a = b then f a else 0) = ∑' a : {a // k a = b}, f a.1 := by
  change _ = ∑' a : ({a | k a = b} : Set A), f a
  rw [tsum_subtype]
  apply tsum_congr
  intro a
  simp [Set.indicator]

/-- Absolute convergence and equality when regrouping a family by arbitrary keys. -/
theorem summable_grouped_fibers {A B E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (k : A → B) (f : A → E) (hf : Summable fun a => ‖f a‖) :
    (Summable fun b => ‖∑' a : {a // k a = b}, f a.1‖) ∧
      (∑' b, ∑' a : {a // k a = b}, f a.1) = ∑' a, f a := by
  have hn := hf.hasSum.tsum_fiberwise k
  refine ⟨hn.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_), ?_⟩
  · exact norm_tsum_le_tsum_norm (hf.subtype _)
  · exact (hf.of_norm.hasSum.tsum_fiberwise k).tsum_eq

/-- Absolute summation commutes with a bounded scalar multiplier on the grouping keys. -/
theorem tsum_grouped_mul {A B 𝕜 : Type*} [RCLike 𝕜]
    (k : A → B) (f : A → 𝕜) (m : B → 𝕜) (hf : Summable fun a => ‖f a‖)
    (C : ℝ) (hm : ∀ b, ‖m b‖ ≤ C) :
    (∑' b, m b * ∑' a : {a // k a = b}, f a.1) = ∑' a, m (k a) * f a := by
  have h : Summable fun a => ‖m (k a) * f a‖ := by
    apply (hf.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro a
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  rw [← (summable_grouped_fibers k _ h).2]
  apply tsum_congr
  intro b
  rw [← tsum_mul_left]
  exact tsum_congr fun a => by rw [a.property]

end SigmaModel
